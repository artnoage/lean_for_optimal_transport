module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Inst.Sec5.ActualCompactFlow
public import EVIPaper.Sec5.LaM22Normalization
public import EVIPaper.Sec5.LaM22MidpointSupport

/-! codex. The original compact HK and SHK theorems of Laschos–Mielke (Theorem 6.6).
The geometric midpoint test forces the scalar endpoint continuity required by the
normalization of Assumption A. Convexity is required on the closed half-line.
The HK flow takes values in finite measures. -/

@[expose] public section

open EVIPaper EVIPaper.Sec2 EVIPaper.Sec5 Filter Topology MeasureTheory Set Metric
open LaM22Normalization LaM22TestMeasures
open scoped ENNReal NNReal

namespace LaM22Normalization

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {K : Set V} [CompactSpace K]
  (m : Measure K) [IsFiniteMeasure m] [m.IsOpenPosMeasure] {E : ℝ → ℝ} {lam : ℝ}

/-- Compact HK conclusion for the original energy assuming only scalar convexity,
right continuity at zero and weak geodesic convexity. -/
theorem originalHK_of_continuousAtZero (hc : ConvexOn ℝ (Ici 0) E)
    (h₀ : ContinuousWithinAt E (Ici 0) 0)
    (hw : WeaklyGeodesicallyConvex (originalEnergy E m) lam) :
    (∃ F : ℝ → HKMeasure K → HKMeasure K, OriginalCompactFlow (originalEnergy E m) lam F) ∧
      ∃ τe : ℝ, 0 < τe ∧ ∀ {τ : ℝ}, 0 < τ → τ ≤ τe → ∀ x ∈ dom (originalEnergy E m),
        ∃ U : ℕ → HKMeasure K, U 0 = x ∧ IsMMScheme (originalEnergy E m) τ U ∧
          ∃ u, IsGeodesicInterpolant τ U u := by
  let hF := normalizedDensity hc h₀
  let ψ := fun z : HKMeasure K ↦ relaxedEnergy _ hF m z
    (energyNegative_ne_top_of_finite_reference hF m z)
  have he : ψ = fun z ↦ originalEnergy E m z - ((E 0 * m.real univ : ℝ) : EReal) :=
    funext (normalized_relaxedEnergy_eq hF m)
  obtain ⟨hψ, htransfer⟩ := transfer_compact_flow he (fun z ↦ relaxedEnergy_ne_bot _ hF m z _)
    (LSC.lowerSemicontinuous_relaxedEnergy_hk_finite m hF) hw
  obtain ⟨⟨F, hflow⟩, hsteps⟩ := cp_main_hk_finite_energy m hF hψ
  refine ⟨⟨F, htransfer F hflow⟩, ?_⟩
  obtain ⟨τe, hτe, hs⟩ := hsteps
  refine ⟨τe, hτe, ?_⟩
  intro τ hτ hle x hx
  have hxψ : x ∈ dom ψ := by rwa [he, dom_sub_real]
  obtain ⟨U, h₀U, hU, hu⟩ := hs hτ hle x hxψ
  refine ⟨U, h₀U, ?_, hu⟩
  change IsMMScheme ψ τ U at hU
  rwa [he, scheme_sub_real_iff] at hU

/-- Compact SHK conclusion with the original energy of each probability measure.
Every positive step admits an exact scheme and a geodesic interpolant. -/
theorem originalSHK_of_continuousAtZero (hc : ConvexOn ℝ (Ici 0) E)
    (h₀ : ContinuousWithinAt E (Ici 0) 0)
    (hw : WeaklyGeodesicallyConvex (fun z : SHKMeasure K ↦ originalEnergy E m z.toHKMeasure) lam) :
    let φ := fun z : SHKMeasure K ↦ originalEnergy E m z.toHKMeasure
    (∃ F : ℝ → SHKMeasure K → SHKMeasure K, OriginalCompactFlow φ lam F) ∧
      ∀ {τ : ℝ}, 0 < τ → ∀ x ∈ dom φ,
        ∃ U : ℕ → SHKMeasure K, U 0 = x ∧ IsMMScheme φ τ U ∧ ∃ u, IsGeodesicInterpolant τ U u := by
  intro φ
  let hF := normalizedDensity hc h₀
  let ψ := fun z : SHKMeasure K ↦ relaxedEnergy _ hF m z.toHKMeasure
    (energyNegative_ne_top_of_finite_reference hF m z.toHKMeasure)
  have he : ψ = fun z ↦ φ z - ((E 0 * m.real univ : ℝ) : EReal) :=
    funext (fun z ↦ normalized_relaxedEnergy_eq hF m z.toHKMeasure)
  obtain ⟨hψ, htransfer⟩ := transfer_compact_flow he
    (fun z ↦ relaxedEnergy_ne_bot _ hF m z.toHKMeasure _)
    (LSC.lowerSemicontinuous_relaxedEnergy_shk_finite m hF) hw
  obtain ⟨⟨F, hflow⟩, hsteps⟩ := cp_main_shk_finite_energy m hF hψ
  refine ⟨⟨F, htransfer F hflow⟩, ?_⟩
  intro τ hτ x hx
  have hxψ : x ∈ dom ψ := by rwa [he, dom_sub_real]
  obtain ⟨U, h₀U, hU, hu⟩ := hsteps hτ x hxψ
  refine ⟨U, h₀U, ?_, hu⟩
  change IsMMScheme ψ τ U at hU
  rwa [he, scheme_sub_real_iff] at hU

end LaM22Normalization

namespace LaM22OriginalCompact

section Midpoints

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
  [SecondCountableTopology X] [CompleteSpace X]

/-- Concentration of every metric midpoint on a specified subset of the base. -/
def MidpointsSupportedOn {Y : Type*} [PseudoMetricSpace Y] (toHK : Y → HKMeasure X)
    (u v : Y) (A : Set X) : Prop :=
  ∀ z : Y, dist u z = dist u v / 2 → dist z v = dist u v / 2 →
    (toHK z).toFiniteMeasure.toMeasure Aᶜ = 0

/-- The two sphere-to-cone midpoint distance identities and positivity of the squared
radius transfer the support bound to all spherical midpoints. -/
theorem shk_midpointsSupportedOn {u v : SHKMeasure X} {A : Set X}
    (h : MidpointsSupportedOn id u.toHKMeasure v.toHKMeasure A) :
    MidpointsSupportedOn SHKMeasure.toHKMeasure u v A := by
  let : Nonempty X := nonempty_of_isProbabilityMeasure u.toProbabilityMeasure.toMeasure
  intro z hz₀ hz₁
  let r := Real.cos (dist u v / 2)
  obtain ⟨hm₀, hm₁, _, hpos⟩ := LaM22SmallComponent.shk_midpoint_as_hk_midpoint u v z hz₀ hz₁
  have hm := h (SHKMeasure.metricCone.scale r z) hm₀ hm₁
  have hcoef : ((r ^ 2).toNNReal : ℝ≥0∞) ≠ 0 :=
    ENNReal.coe_ne_zero.mpr (Real.toNNReal_pos.mpr (lt_of_lt_of_le (by norm_num) hpos)).ne'
  change ((r ^ 2).toNNReal • z.toHKMeasure.toFiniteMeasure).toMeasure Aᶜ = 0 at hm
  simpa only [FiniteMeasure.toMeasure_smul, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul,
    mul_eq_zero, hcoef, false_or] using hm

variable (m : Measure X) [IsFiniteMeasure m]

/-- For weights with a fixed small-block mass ratio, every sufficiently late pair
confines all its HK midpoints to the background and contracted block. -/
def SupportedTestBlocks (s : Blocks m) (M : ℝ≥0) : Prop :=
  ∀ (a b : ℕ → ℝ≥0) (ha : ∀ n, a n < 1) (hb : ∀ n, b n < 1),
    (∀ n, 0 < a n ∧ a n < 1 / 2 ∧ 0 < b n ∧ b n < 1 / 2 ∧ b n = M * a n) →
    Tendsto a atTop (𝓝 0) → Tendsto b atTop (𝓝 0) →
    ∀ᶠ n in atTop, MidpointsSupportedOn id
      (endpoint m s.background_nonzero s.source_nonzero (a n) (ha n).le).toHKMeasure
      (endpoint m s.background_nonzero s.target_nonzero (b n) (hb n).le).toHKMeasure
      (s.background ∪ s.contracted)

private theorem continuousWithinAt_zero_of_test_midpoints {Y : Type*} [MetricSpace Y]
    (lift : SHKMeasure X → Y) (toHK : Y → HKMeasure X) (hlift : Continuous lift)
    (htoHK : Continuous toHK) (hcomp : ∀ u, toHK (lift u) = u.toHKMeasure)
    (hmid : ∀ (u v : SHKMeasure X) (A : Set X),
      MidpointsSupportedOn id u.toHKMeasure v.toHKMeasure A →
      MidpointsSupportedOn toHK (lift u) (lift v) A)
    {E : ℝ → ℝ} {lam : ℝ} (hc : ConvexOn ℝ (Ici 0) E)
    (hw : WeaklyGeodesicallyConvex (fun y ↦ originalEnergy E m (toHK y)) lam)
    (s : Blocks m) (M : ℝ≥0) (hM : 1 < M) (hblocks : SupportedTestBlocks m s M) :
    ContinuousWithinAt E (Ici 0) 0 := by
  obtain ⟨l, F, hlim, hle, hF, hEF⟩ := exists_normalized_density_and_jump hc
  let c := l * m.real univ
  let J := E 0 - l
  let R (z : HKMeasure X) := relaxedEnergy F hF m z
    (energyNegative_ne_top_of_finite_reference hF m z)
  let ψ (y : Y) := R (toHK y) + (c : EReal)
  let vac (y : Y) := m.real {x | measureDensity (toHK y) m x = 0}
  have hJ : 0 ≤ J := sub_nonneg.mpr hle
  have hsplit (y : Y) : originalEnergy E m (toHK y) = ψ y + ((J * vac y : ℝ) : EReal) := by
    rw [originalEnergy_eq_relaxed_add_vacuum hF hJ (fun r _ ↦ hEF r) m (toHK y)]
    simp only [ψ, R, c, vac, EReal.coe_add, add_assoc]
  have hR : LowerSemicontinuous (fun y ↦ R (toHK y)) :=
    (LSC.lowerSemicontinuous_relaxedEnergy_hk_finite m hF).comp htoHK
  have hψ : LowerSemicontinuous ψ := by
    simpa only [ψ, EReal.coe_neg, sub_eq_add_neg, neg_neg] using
      lowerSemicontinuous_sub_real hR (-c)
  obtain ⟨a, b, ha, hb, hab, hta, htb, hu, hv, _, _, he, hEu, hEv⟩ :=
    s.exists_test_sequences m M hM hF
  let u n := endpoint m s.background_nonzero s.source_nonzero (a n) (ha n).le
  let v n := endpoint m s.background_nonzero s.target_nonzero (b n) (hb n).le
  let w := SHKMeasure.normalizedBlock m s.background s.background_nonzero
  let e := m.real s.background * F (m.real s.background)⁻¹
  let f n := (R (u n).toHKMeasure).toReal + c
  let g n := (R (v n).toHKMeasure).toReal + c
  have hbase : ψ (lift w) = ((e + c : ℝ) : EReal) := by
    simp only [ψ, hcomp, EReal.coe_add]
    exact congrArg (· + (c : EReal)) he
  have hf (n : ℕ) : ψ (lift (u n)) = (f n : EReal) := by
    simp only [ψ, hcomp, f, EReal.coe_add]
    simp only [R, u, endpoint_energy m hF s.background_measurable
      s.source_measurable s.source_disjoint, EReal.toReal_coe]
  have hg (n : ℕ) : ψ (lift (v n)) = (g n : EReal) := by
    simp only [ψ, hcomp, g, EReal.coe_add]
    simp only [R, v, endpoint_energy m hF s.background_measurable
      s.target_measurable s.target_disjoint, EReal.toReal_coe]
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hblocks a b ha hb hab hta htb)
  let δ := m.real s.source / 2 - m.real s.contracted
  have hgap (n : ℕ) (z : Y) (hl : dist (lift (u (n + N))) z =
      dist (lift (u (n + N))) (lift (v (n + N))) / 2)
      (hr : dist z (lift (v (n + N))) = dist (lift (u (n + N))) (lift (v (n + N))) / 2) :
      δ + (vac (lift (u (n + N))) + vac (lift (v (n + N)))) / 2 ≤ vac z := by
    let i := n + N
    have hz := hmid (u i) (v i) _ (hN i (Nat.le_add_left N n)) z hl hr
    simpa only [δ, vac, hcomp, u, v, i] using (s.vacuum_excess m (hab i).1 (ha i)
      (hab i).2.2.1 (hb i) (toHK z) hz).2
  have htail := tendsto_add_atTop_nat N
  have hz := jump_eq_zero_of_midpoint_vacuum_gap hJ (sub_pos.mpr s.volume_lt) hsplit hw
    (hψ (lift w)) hbase ((hlift.tendsto w).comp (hu.comp htail))
    ((hlift.tendsto w).comp (hv.comp htail)) (fun n ↦ hf (n + N)) (fun n ↦ hg (n + N))
    ((hEu.add_const c).comp htail) ((hEv.add_const c).comp htail) hgap
  apply continuousWithinAt_Ioi_iff_Ici.mp
  change Tendsto E _ (𝓝 (E 0))
  rwa [sub_eq_zero.mp hz]

/-- Weak HK convexity forces continuity at zero once the geometric test family is supplied. -/
theorem continuousWithinAt_zero_hk_of_supportedTestBlocks {E : ℝ → ℝ} {lam : ℝ}
    (hc : ConvexOn ℝ (Ici 0) E) (hw : WeaklyGeodesicallyConvex (originalEnergy E m) lam)
    {s : Blocks m} {M : ℝ≥0} (hM : 1 < M) (hs : SupportedTestBlocks m s M) :
    ContinuousWithinAt E (Ici 0) 0 :=
  continuousWithinAt_zero_of_test_midpoints m SHKMeasure.toHKMeasure id
    SHKMeasure.lipschitzWith_toHKMeasure.continuous continuous_id (fun _ ↦ rfl)
    (fun _ _ _ h ↦ h) hc hw s M hM hs

/-- Weak SHK convexity alone suffices, using the same HK midpoint confinement. -/
theorem continuousWithinAt_zero_shk_of_supportedTestBlocks {E : ℝ → ℝ} {lam : ℝ}
    (hc : ConvexOn ℝ (Ici 0) E)
    (hw : WeaklyGeodesicallyConvex (fun z : SHKMeasure X ↦ originalEnergy E m z.toHKMeasure) lam)
    {s : Blocks m} {M : ℝ≥0} (hM : 1 < M) (hs : SupportedTestBlocks m s M) :
    ContinuousWithinAt E (Ici 0) 0 :=
  continuousWithinAt_zero_of_test_midpoints m id SHKMeasure.toHKMeasure continuous_id
    SHKMeasure.lipschitzWith_toHKMeasure.continuous (fun _ ↦ rfl)
    (fun _ _ _ ↦ shk_midpointsSupportedOn) hc hw s M hM hs

/-- It suffices to localize midpoints for the individual pairs with strict cross-block slack.
The small weights and their fixed ratio then provide the required tail of every test sequence. -/
private theorem supportedTestBlocks_of_cross_slack (s : Blocks m) {D q r : ℝ}
    (hr : LaM22EndpointGeometry.RadiusConditions D q r) (M : ℝ≥0)
    (hsupp : ∀ (a b : ℝ≥0) (_ : 0 < a) (ha : a < 1) (hb : b < 1), b = M * a →
      q * Real.cos (D - 2 * r) ^ 2 <
        Real.sqrt ((1 - (b : ℝ)) / (1 - (a : ℝ))) * Real.cos (r + r ^ 2) ^ 2 →
      MidpointsSupportedOn id
        (endpoint m s.background_nonzero s.source_nonzero a ha.le).toHKMeasure
        (endpoint m s.background_nonzero s.target_nonzero b hb.le).toHKMeasure
        (s.background ∪ s.contracted)) :
    SupportedTestBlocks m s M := by
  intro a b ha hb hab hta htb
  have hRa : Tendsto (fun n ↦ (a n : ℝ)) atTop (𝓝 0) :=
    NNReal.continuous_coe.continuousAt.tendsto.comp hta
  have hRb : Tendsto (fun n ↦ (b n : ℝ)) atTop (𝓝 0) :=
    NNReal.continuous_coe.continuousAt.tendsto.comp htb
  filter_upwards [hr.eventually_cross_slack hRa hRb] with n hn
  exact hsupp (a n) (b n) (hab n).1 (ha n) (hb n) (hab n).2.2.2.2 hn

end Midpoints

section GeometricTests

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [Nontrivial V] [MeasurableSpace V] [BorelSpace V] {K : Set V}

/-- The geometric test family exists for the actual restricted Haar measure on every
positive-dimensional compact Euclidean domain with nonempty interior. -/
theorem exists_supported_test_blocks (μ : Measure V) [μ.IsAddHaarMeasure] (hK : IsCompact K)
    (hint : (interior K).Nonempty) :
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let m := μ.comap (Subtype.val : K → V)
    let : IsFiniteMeasure m := finiteMeasure_comap_compact μ hK
    ∃ (s : Blocks m) (M : ℝ≥0), 1 < M ∧ SupportedTestBlocks m s M := by
  intro _ m _
  obtain ⟨x, y, r, s, _, _, hr, hx, _, hB, hA, hT, hC⟩ := exists_test_blocks μ hK hint
  let q := (Real.cos (dist x y))⁻¹
  let M := (q ^ 2).toNNReal
  have hM : (M : ℝ) = q ^ 2 := Real.coe_toNNReal _ (sq_nonneg q)
  have hM₁ : 1 < M := by
    change (1 : ℝ) < M
    rw [hM]
    exact one_lt_pow₀ hr.one_lt_q (by norm_num)
  let o : K := ⟨x, interior_subset (hx (mem_closedBall_self hr.pos.le))⟩
  have hAclosed : IsClosed s.source := by
    rw [hA]
    exact isClosed_closedBall.preimage continuous_subtype_val
  have hTclosed : IsClosed s.target := by
    rw [hT]
    exact isClosed_closedBall.preimage continuous_subtype_val
  have hnear (p : K) (hp : p ∈ s.source) (t : K) (ht : t ∈ s.target) :
      dist p t ≤ r + r ^ 2 := by
    rw [hA] at hp
    rw [hT] at ht
    exact (dist_triangle_right (p : V) (t : V) x).trans (add_le_add hp ht)
  have hfar (p : K) (hp : p ∈ s.background) (t : K) (ht : t ∈ s.target) :
      dist x y - 2 * r ≤ dist p t := by
    rw [hB] at hp
    rw [hT] at ht
    change dist (p : V) y ≤ r at hp
    change dist (t : V) x ≤ r ^ 2 at ht
    have hd := dist_triangle4_right x y (t : V) (p : V)
    rw [dist_comm x (t : V), dist_comm y (p : V), dist_comm (t : V) (p : V)] at hd
    change dist x y - 2 * r ≤ dist (p : V) (t : V)
    nlinarith only [hd, hp, ht, mul_nonneg hr.pos.le (sub_nonneg.mpr hr.lt_one.le)]
  refine ⟨s, M, hM₁, supportedTestBlocks_of_cross_slack m s hr M ?_⟩
  intro a b ha₀ ha hb hab hcross z hleft hright
  let u := (endpoint m s.background_nonzero s.source_nonzero a ha.le).toHKMeasure
  let v := (endpoint m s.background_nonzero s.target_nonzero b hb.le).toHKMeasure
  let k := Real.sqrt ((1 - (b : ℝ)) / (1 - (a : ℝ)))
  have hplan := LaM22BlockOptimality.ae_endpointPair m s o hr hAclosed hTclosed
    hnear hfar ha₀ ha hb hM hab hcross
  have hsupport := LaM22MidpointSupport.hk_midpoint_supported hK.isClosed o x (closedBall y r)
    (k := k) hr u v z hleft hright (by
      intro α hα hcost
      simpa only [← hB, ← hA, ← hT] using hplan α hα hcost)
  simpa only [id_eq, hB, hC, preimage_union] using hsupport

/-- Under Assumption A for either metric, the original density is right-continuous
at zero. This uses the endpoint value in the full original energy before any normalization. -/
theorem continuousWithinAt_zero (μ : Measure V) [μ.IsAddHaarMeasure] (hK : IsCompact K)
    (hint : (interior K).Nonempty) {E : ℝ → ℝ} (hc : ConvexOn ℝ (Ici 0) E) {lam : ℝ} :
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let m := μ.comap (Subtype.val : K → V)
    let : IsFiniteMeasure m := finiteMeasure_comap_compact μ hK
    (WeaklyGeodesicallyConvex (originalEnergy E m) lam ∨
      WeaklyGeodesicallyConvex (fun z : SHKMeasure K ↦ originalEnergy E m z.toHKMeasure) lam) →
    ContinuousWithinAt E (Ici 0) 0 := by
  intro _ m _ hw
  obtain ⟨s, M, hM, hs⟩ := exists_supported_test_blocks μ hK hint
  rcases hw with hk | shk
  · exact continuousWithinAt_zero_hk_of_supportedTestBlocks m hc hk hM hs
  · exact continuousWithinAt_zero_shk_of_supportedTestBlocks m hc shk hM hs

end GeometricTests

section CompactConclusions

variable {X : Type*} [MeasurableSpace X] (m : Measure X) [IsFiniteMeasure m]
    {Y : Type*} [MetricSpace Y] (toHK : Y → HKMeasure X)

/-- Both clauses of the printed Theorem 6.6, for the same global flow.
The finite upper density bound and positive lower bound are a.e. bounds for the actual
Radon–Nikodym derivative. Uniqueness compares curves at all times of the closed half-line. -/
structure Theorem66Flow (E : ℝ → ℝ) (lam : ℝ) (F : ℝ → Y → Y) : Prop where
  original : OriginalCompactFlow (fun x ↦ originalEnergy E m (toHK x)) lam F
  boundedDensity : ∀ x : Y, (toHK x).toFiniteMeasure.toMeasure ≪ m →
    (∃ a b : ℝ, 0 < a ∧ ∀ᵐ p ∂m, a ≤ measureDensity (toHK x) m p ∧
      measureDensity (toHK x) m p ≤ b) → ∀ T : ℝ, 0 ≤ T →
    FiniteEnergyMMConvergence (fun y ↦ originalEnergy E m (toHK y)) F x T
      (min 1 (1 / (12 * ell lam + 1)))
  closureUnique : ∀ x ∈ closure (dom fun y ↦ originalEnergy E m (toHK y)), F 0 x = x ∧
    ∀ (u : ℝ → Y), u 0 = x → ContinuousOn u (Ici (0 : ℝ)) →
      (∀ t : ℝ, 0 < t → u t ∈ dom fun y ↦ originalEnergy E m (toHK y)) →
      (∀ (w : Y) (t : ℝ), 0 < t →
        upperRightDini (fun r ↦ 1 / 2 * dist (u r) w ^ 2) t +
          ((lam / 2 * dist (u t) w ^ 2 : ℝ) : EReal) ≤
            originalEnergy E m (toHK w) - originalEnergy E m (toHK (u t))) →
      ∀ t : ℝ, 0 ≤ t → u t = F t x

/-- Derive the printed initial-data quantifiers from the finite-energy flow estimates. -/
private theorem theorem66Flow_of_normalized {E : ℝ → ℝ} {lam : ℝ} {F : ℝ → Y → Y}
    (hE : IsEnergyDensity (fun r ↦ E r - E 0))
    (hF : OriginalCompactFlow (fun x ↦ originalEnergy E m (toHK x)) lam F) :
    Theorem66Flow m toHK E lam F := by
  have hbot : NeverBot (fun x ↦ originalEnergy E m (toHK x)) := by
    apply (neverBot_sub_real_iff _ (E 0 * m.real univ)).mp
    intro y
    change originalEnergy E m (toHK y) - ((E 0 * m.real univ : ℝ) : EReal) ≠ ⊥
    rw [← normalized_relaxedEnergy_eq hE m (toHK y)]
    exact relaxedEnergy_ne_bot _ hE m (toHK y) _
  refine ⟨hF, ?_, ?_⟩
  · rintro x hac ⟨a, b, _, hab⟩ T hT
    exact hF.finiteEnergy.convergence x (originalEnergy_mem_dom_of_bounded_density hE m
      (toHK x) hac (hab.mono fun _ hp ↦ hp.2)) T hT
  · intro x _
    refine ⟨hF.finiteEnergy.flow.map_zero x (mem_univ x), ?_⟩
    rintro u rfl hcont hdom he t ht
    exact hF.unique_complete hbot hcont hdom he t ht

end CompactConclusions

section OriginalTheorem

variable {d : ℕ} (hd : 0 < d) {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
  (hconv : Convex ℝ K) (hint : (interior K).Nonempty) {E : ℝ → ℝ}
  (hc : ConvexOn ℝ (Ici 0) E) {lam : ℝ}

include hd hconv hint hc

/-- Laschos–Mielke Theorem 6.6 for HK on a positive-dimensional compact convex
Euclidean domain with interior. The solution takes values in all finite measures. -/
theorem originalHK :
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let m := volume.comap (Subtype.val : K → EuclideanSpace ℝ (Fin d))
    let : IsFiniteMeasure m := finiteMeasure_comap_compact volume hK
    WeaklyGeodesicallyConvex (originalEnergy E m) lam →
      (∃ F : ℝ → HKMeasure K → HKMeasure K, Theorem66Flow m id E lam F) ∧
      ∃ τe : ℝ, 0 < τe ∧ ∀ {τ : ℝ}, 0 < τ → τ ≤ τe → ∀ x ∈ dom (originalEnergy E m),
        ∃ U : ℕ → HKMeasure K, U 0 = x ∧ IsMMScheme (originalEnergy E m) τ U ∧
          ∃ u, IsGeodesicInterpolant τ U u := by
  intro _ m _ hw
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let : m.IsOpenPosMeasure := (compactLebesgue_conditions hK hconv hint).2
  have h₀ := continuousWithinAt_zero volume hK hint hc (Or.inl hw)
  obtain ⟨⟨F, hF⟩, hsteps⟩ := originalHK_of_continuousAtZero m hc h₀ hw
  exact ⟨⟨F, theorem66Flow_of_normalized m id (normalizedDensity hc h₀) hF⟩, hsteps⟩

/-- Laschos–Mielke Theorem 6.6 for SHK, using only weak convexity on probabilities.
The complete flow is probability-valued and each positive step admits exact interpolants. -/
theorem originalSHK :
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let m := volume.comap (Subtype.val : K → EuclideanSpace ℝ (Fin d))
    let : IsFiniteMeasure m := finiteMeasure_comap_compact volume hK
    let φ := fun z : SHKMeasure K ↦ originalEnergy E m z.toHKMeasure
    WeaklyGeodesicallyConvex φ lam →
      (∃ F : ℝ → SHKMeasure K → SHKMeasure K, Theorem66Flow m SHKMeasure.toHKMeasure E lam F) ∧
      ∀ {τ : ℝ}, 0 < τ → ∀ x ∈ dom φ,
        ∃ U : ℕ → SHKMeasure K, U 0 = x ∧ IsMMScheme φ τ U ∧ ∃ u, IsGeodesicInterpolant τ U u := by
  intro _ m _ φ hw
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let : m.IsOpenPosMeasure := (compactLebesgue_conditions hK hconv hint).2
  have h₀ := continuousWithinAt_zero volume hK hint hc (Or.inr hw)
  obtain ⟨⟨F, hF⟩, hsteps⟩ := originalSHK_of_continuousAtZero m hc h₀ hw
  exact ⟨⟨F, theorem66Flow_of_normalized m SHKMeasure.toHKMeasure
    (normalizedDensity hc h₀) hF⟩, hsteps⟩

end OriginalTheorem

end LaM22OriginalCompact
