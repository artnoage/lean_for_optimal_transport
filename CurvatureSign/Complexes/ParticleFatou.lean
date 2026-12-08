module

public import CurvatureSign.Complexes.ParticleQuotient

/-!
# Fatou's inequality for the Wasserstein up-product

Author: codex
-/

@[expose] public section

namespace CurvatureSign

open Set Filter Topology MeasureTheory GradientFlows EVIPaper.Sec2 EVIPaper.Sec5
open scoped ENNReal

private abbrev timeFilter := 𝓝[>] (0:ℝ) ×ˢ 𝓝[>] (0:ℝ)

private theorem measurable_liminf_continuous_slices {Y I : Type*}
    [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (l : Filter I) [l.IsCountablyGenerated] (f : I → Y → ℝ≥0∞) (hf : ∀ i, Continuous (f i)) :
    Measurable (fun y ↦ l.liminf (fun i ↦ f i y)) := by
  obtain ⟨U,hU⟩ := l.exists_antitone_basis
  have formula (y : Y) : l.liminf (fun i ↦ f i y) = ⨆ n, ⨅ i ∈ U n, f i y := by
    simpa [liminf,sInf_image] using (hU.toHasBasis.map (fun i ↦ f i y)).limsInf_eq_iSup_sInf
  simp_rw [formula]
  exact Measurable.iSup fun n ↦ (upperSemicontinuous_biInf
    (fun i (_ : i ∈ U n) ↦ (hf i).upperSemicontinuous)).measurable

private noncomputable def shift (K x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (x+K)

private theorem continuous_shift (K : ℝ) : Continuous (shift K) :=
  ENNReal.continuous_ofReal.comp (continuous_id.add continuous_const)

private theorem monotone_shift (K : ℝ) : Monotone (shift K) :=
  fun _ _ h ↦ ENNReal.ofReal_le_ofReal (by linarith only [h])

private theorem shift_pairing {Y : Type*} [MetricSpace Y] (K : ℝ) {γ η : ℝ → Y}
    (hγ : IsGeodesic γ) (hη : IsGeodesic η) (h0 : γ 0 = η 0) :
    shift K (upProd γ η) = timeFilter.liminf (fun u ↦ shift K (Theta γ η u.1 u.2)) :=
  (monotone_shift K).map_liminf_of_continuousAt _ (continuous_shift K).continuousAt
    (isBoundedUnder_Theta_le hγ hη h0).isCoboundedUnder_ge (isBoundedUnder_Theta_ge hγ hη h0)

variable {X : Type*} [MetricSpace X] [CompactSpace X]
private theorem length_product_bound (a b c d : X) :
    dist a b * dist c d ≤ Metric.diam (univ : Set X)^2 := by
  rw [sq]
  exact mul_le_mul (Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ a) (mem_univ b))
    (Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ c) (mem_univ d))
    dist_nonneg Metric.diam_nonneg

variable [MeasurableSpace (particleGeodesics X)] [BorelSpace (particleGeodesics X)]

/-- The up-product on pairs of paths with a common origin has a Borel extension
to all path pairs. It is the real value of a shifted nonnegative lower limit. -/
theorem exists_measurable_particle_pairing :
    ∃ F : particleGeodesics X × particleGeodesics X → ℝ, Measurable F ∧
      ∀ p q, particlePath p 0 = particlePath q 0 → F (p,q) = upProd (particlePath p) (particlePath q) := by
  let : CompactSpace (particleGeodesics X) := isCompact_iff_compactSpace.mp (isCompact_particleGeodesics X)
  let K := Metric.diam (univ : Set X)^2
  let f (u : ℝ × ℝ) (z : particleGeodesics X × particleGeodesics X) :=
    shift K (Theta (particlePath z.1) (particlePath z.2) u.1 u.2)
  have hm := measurable_liminf_continuous_slices timeFilter f
    (fun u ↦ (continuous_shift K).comp (continuous_particle_Theta u.1 u.2))
  refine ⟨fun z ↦ (timeFilter.liminf fun u ↦ f u z).toReal-K,hm.ennreal_toReal.sub_const K,?_⟩
  intro p q eq
  have hg := particlePath_geodesic p
  have hh := particlePath_geodesic q
  have bound := (abs_le.mp (abs_upProd_le hg hh eq)).1
  have hK := length_product_bound (particlePath p 0) (particlePath p 1) (particlePath q 0) (particlePath q 1)
  change (timeFilter.liminf (fun u ↦ shift K (Theta (particlePath p) (particlePath q) u.1 u.2))).toReal-K = _
  rw [← shift_pairing K hg hh eq,shift,ENNReal.toReal_ofReal (by dsimp [K]; linarith only [bound,hK])]
  ring

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The particle up-product is integrable under every probability law on a pair
of measurable paths with a common initial position almost surely. -/
theorem integrable_particle_upProd (ν : ProbabilityMeasure Ω) {p q : Ω → particleGeodesics X}
    (hp : Measurable p) (hq : Measurable q)
    (origin : ∀ᵐ ω ∂ν.toMeasure, particlePath (p ω) 0 = particlePath (q ω) 0) :
    Integrable (fun ω ↦ upProd (particlePath (p ω)) (particlePath (q ω))) ν.toMeasure := by
  obtain ⟨F,hm,agree⟩ := exists_measurable_particle_pairing (X := X)
  apply Integrable.of_bound ((hm.comp (hp.prodMk hq)).aestronglyMeasurable.congr
    (origin.mono fun ω h ↦ agree (p ω) (q ω) h)) (Metric.diam (univ : Set X)^2)
  filter_upwards [origin] with ω eq
  exact (abs_upProd_le (particlePath_geodesic _) (particlePath_geodesic _) eq).trans (length_product_bound ..)

private theorem shift_integral (ν : ProbabilityMeasure Ω) {f : Ω → ℝ} (K : ℝ)
    (hf : Integrable f ν.toMeasure) (nn : ∀ᵐ ω ∂ν.toMeasure, 0 ≤ f ω + K) :
    shift K (∫ ω, f ω ∂ν.toMeasure) = ∫⁻ ω, shift K (f ω) ∂ν.toMeasure := by
  have h := ofReal_integral_eq_lintegral_ofReal (hf.add (integrable_const K)) nn
  simpa only [shift,Pi.add_apply,integral_add hf (integrable_const K),integral_const,
    probReal_univ,one_smul] using h

variable [MeasurableSpace X] [BorelSpace X]

/-- For two prescribed Wasserstein geodesics with common origin, any joint law
representing both arms with almost surely equal particle origins satisfies the
expected up-product inequality. -/
theorem integral_particle_upProd_le {α β : ProbabilityMeasure (particleGeodesics X)}
    {ξ η : ℝ → Wasserstein X 2} (hα : IsParticleLift α ξ) (hβ : IsParticleLift β η)
    (gξ : IsGeodesic ξ) (gη : IsGeodesic η) (eq : ξ 0 = η 0)
    (ν : ProbabilityMeasure Ω) {p q : Ω → particleGeodesics X}
    (hp : Measurable p) (hq : Measurable q) (lp : ν.map p = α) (lq : ν.map q = β)
    (origin : ∀ᵐ ω ∂ν.toMeasure, particlePath (p ω) 0 = particlePath (q ω) 0) :
    (∫ ω, upProd (particlePath (p ω)) (particlePath (q ω)) ∂ν.toMeasure) ≤ upProd ξ η := by
  let K := Metric.diam (univ : Set X)^2
  let P (ω : Ω) := upProd (particlePath (p ω)) (particlePath (q ω))
  let T (u : ℝ × ℝ) (ω : Ω) := Theta (particlePath (p ω)) (particlePath (q ω)) u.1 u.2
  have left (a : ℝ) : Measurable (fun ω ↦ particlePath (p ω) a) := (continuous_particlePath a).measurable.comp hp
  have right (a : ℝ) : Measurable (fun ω ↦ particlePath (q ω) a) := (continuous_particlePath a).measurable.comp hq
  have hT (u : ℝ × ℝ) : Measurable (T u) := by
    have radial := (((left 0).dist (left u.1)).pow_const (2:ℕ)).add (((right 0).dist (right u.2)).pow_const (2:ℕ))
    exact (radial.sub (((left u.1).dist (right u.2)).pow_const (2:ℕ))).div_const _
  have Ppos : ∀ᵐ ω ∂ν.toMeasure, 0 ≤ P ω + K := by
    filter_upwards [origin] with ω h
    have H := (abs_upProd_le (particlePath_geodesic _) (particlePath_geodesic _) h).trans (length_product_bound ..)
    exact neg_le_iff_add_nonneg.mp (abs_le.mp H).1
  have boundW : dist (ξ 0) (ξ 1) * dist (η 0) (η 1) ≤ K := by
    dsimp only [K]
    rw [sq]
    exact mul_le_mul (wasserstein_two_dist_le_diam _ _) (wasserstein_two_dist_le_diam _ _)
      dist_nonneg Metric.diam_nonneg
  have Wpos : 0 ≤ upProd ξ η + K :=
    neg_le_iff_add_nonneg.mp (abs_le.mp ((abs_upProd_le gξ gη eq).trans boundW)).1
  have particle : ∀ᵐ ω ∂ν.toMeasure, shift K (P ω) = timeFilter.liminf (fun u ↦ shift K (T u ω)) :=
    origin.mono fun ω h ↦ shift_pairing K (particlePath_geodesic _) (particlePath_geodesic _) h
  have quotient : ∀ᶠ u in timeFilter, (∫⁻ ω, shift K (T u ω) ∂ν.toMeasure) ≤ shift K (Theta ξ η u.1 u.2) := by
    filter_upwards [eventually_dbl_mem] with u hu
    have hb : ∀ᵐ ω ∂ν.toMeasure, |T u ω| ≤ K := origin.mono fun ω h ↦
      (abs_Theta_le (particlePath_geodesic _) (particlePath_geodesic _) h hu.1 hu.2).trans (length_product_bound ..)
    have hi := Integrable.of_bound (hT u).aestronglyMeasurable K hb
    rw [← shift_integral ν K hi (hb.mono fun ω h ↦ neg_le_iff_add_nonneg.mp (abs_le.mp h).1)]
    exact monotone_shift K (integral_particle_Theta_le hα hβ gξ gη ν hp hq lp lq hu.1 hu.2)
  have fatou := lintegral_liminf_le (μ := ν.toMeasure) (u := timeFilter)
    (fun u ↦ (continuous_shift K).measurable.comp (hT u))
  have comparison : shift K (∫ ω, P ω ∂ν.toMeasure) ≤ shift K (upProd ξ η) := calc
    _ = ∫⁻ ω, shift K (P ω) ∂ν.toMeasure :=
      shift_integral ν K (integrable_particle_upProd ν hp hq origin) Ppos
    _ = _ := lintegral_congr_ae particle
    _ ≤ _ := fatou
    _ ≤ _ := liminf_le_liminf quotient
    _ = _ := (shift_pairing K gξ gη eq).symm
  exact le_of_add_le_add_right ((ENNReal.ofReal_le_ofReal_iff Wpos).mp comparison)

end CurvatureSign
