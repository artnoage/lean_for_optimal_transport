module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Inst.Sec3.SphericalNecessity
public import EVIPaper.Sec3.PowerDivergence
public import EVIPaper.Sec3.ReactionObstruction
public import EVIPaper.Sec4.NegativePowers

/-! The SHK convexity obstruction for the divergence defined only on absolutely
continuous probabilities, as in Mielke–Zhu (1.5). Author: codex. -/

@[expose] public section

namespace EVIPaper.Sec4.PowerDivergence

open MeasureTheory Sec2 Sec3 Sec3.RigidityDilution Set
open scoped ENNReal

/-- The subunit power divergence of (1.5), with `+∞` on every probability having a
nonzero singular part. The exponent in the results below lies strictly between 0 and 1. -/
noncomputable def subunit {X : Type*} [MeasurableSpace X] (π : Measure X) [IsProbabilityMeasure π] (q : ℝ)
    (ν : SHKMeasure X) : EReal := by
  classical
  exact if ν.toProbabilityMeasure.toMeasure ≪ π then
    ((∫ x, Sec3.PowerDivergence.phi q (measureDensity ν.toHKMeasure π x) ∂π : ℝ) : EReal)
    else ⊤

private theorem subunit_ac {X : Type*} [MeasurableSpace X] (π : Measure X)
    [IsProbabilityMeasure π] {q : ℝ} (hq : 0 < q) (hq' : q < 1) (ν : SHKMeasure X)
    (hac : ν.toProbabilityMeasure.toMeasure ≪ π) :
    subunit π q ν = (((∫ x, measureDensity ν.toHKMeasure π x ^ q ∂π)-1)/(q*(q-1)) : ℝ) := by
  classical
  rw [subunit, ite_eq_left hac]
  congr 1
  have hmass : ∫ x, measureDensity ν.toHKMeasure π x ∂π = 1 := by
    change ∫ x, (ν.toProbabilityMeasure.toMeasure.rnDeriv π x).toReal ∂π = 1
    rw [Measure.integral_toReal_rnDeriv hac]; simp
  have hi : Integrable (measureDensity ν.toHKMeasure π) π := Measure.integrable_toReal_rnDeriv
  have hint : Integrable (fun x ↦ measureDensity ν.toHKMeasure π x ^ q) π := by
    apply ((integrable_const (1 : ℝ)).add hi).mono' (by fun_prop)
    filter_upwards with x
    have hx := measureDensity_nonneg ν.toHKMeasure π x
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx _)]
    by_cases h : measureDensity ν.toHKMeasure π x ≤ 1
    · have h' := Real.rpow_le_one hx h hq.le
      change _ ≤ 1 + measureDensity ν.toHKMeasure π x
      linarith
    · have h' := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) hq'.le
      rw [Real.rpow_one] at h'
      change _ ≤ 1 + measureDensity ν.toHKMeasure π x
      linarith
  exact Sec3.PowerDivergence.integral_phi_probability π hi hmass hint

/-- Pulling an extended-real functional back by a positive affine change of its finite
values carries its endpoint convexity inequality and rescales curvature. -/
private theorem hasEndpointGeodesics_affine {X : Type*} [PseudoMetricSpace X]
    {D : X → EReal} {a b k : ℝ} (ha : 0 < a) (hD : NeverBot D) (hw : WeaklyGeodesicallyConvex D k) :
    let F (x : X) := if D x < ⊤ then ((a*(D x).toReal+b : ℝ) : EReal) else ⊤
    HasEndpointGeodesics F (a*k) := by
  classical
  intro F x hx y hy
  have hdom (z : X) : z ∈ dom F ↔ z ∈ dom D := by
    change (if D z < ⊤ then ((a*(D z).toReal+b : ℝ) : EReal) else ⊤) < ⊤ ↔ D z < ⊤
    split_ifs with h
    · exact iff_of_true (EReal.coe_lt_top _) h
    · exact iff_of_false (lt_irrefl _) h
  obtain ⟨σ, hσ, he⟩ := hasEndpointGeodesics_of_weak hw x ((hdom _).mp hx) y ((hdom _).mp hy)
  refine ⟨σ, hσ, ?_⟩
  intro h0 h1 t ht
  have he' := he ((hdom _).mp h0) ((hdom _).mp h1) t ht
  have hfin := he'.trans_lt (EReal.coe_lt_top _)
  have heR := EReal.toReal_le_toReal he' (hD _) (EReal.coe_ne_top _)
  simp only [EReal.toReal_coe] at heR
  have hx0 : D (σ 0) < ⊤ := (hdom _).mp h0
  have hx1 : D (σ 1) < ⊤ := (hdom _).mp h1
  simp only [F, ite_eq_left hfin, ite_eq_left hx0, ite_eq_left hx1, EReal.toReal_coe, EReal.coe_le_coe_iff]
  linarith only [mul_le_mul_of_nonneg_left heR ha.le]

/-- The obstruction for the actual divergence on the uniform Haar probability: any
positive-dimensional closed Euclidean body with nonempty interior and unit reference
mass works. Multiplying ambient Haar measure by a positive scalar permits this
probability normalisation on every compact convex body of positive volume. -/
theorem not_weaklyGeodesicallyConvex_subunit {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (m : Measure V) [m.IsAddHaarMeasure] {K : Set V} (hK : IsClosed K)
    (hi : (interior K).Nonempty) (hd : 1 ≤ Module.finrank ℝ V)
    [IsProbabilityMeasure (m.comap (Subtype.val : K → V))] {q : ℝ} (hq : 0 < q) (hq' : q < 1)
    (hout : ¬ QRange (Module.finrank ℝ V) q) (lam : ℝ) :
    letI := hK.completeSpace_coe
    ¬ WeaklyGeodesicallyConvex (subunit (m.comap (Subtype.val : K → V)) q) lam := by
  classical
  let _ := hK.completeSpace_coe
  let π := m.comap (Subtype.val : K → V)
  let D := subunit π q
  let a := q*(1-q)
  have ha : 0 < a := mul_pos hq (sub_pos.mpr hq')
  have hb : NeverBot D := by intro ν; simp only [D, subunit]; split_ifs <;> simp
  intro hw
  let F (ν : SHKMeasure K) := if D ν < ⊤ then ((a*(D ν).toReal-1 : ℝ) : EReal) else ⊤
  have hF : HasEndpointGeodesics F (a*lam) := hasEndpointGeodesics_affine (b := -1) ha hb hw
  have hagrees : CalibratedGraph.AgreesOnInteriorProbabilityDensities m K (Ioi 0)
      (fun c ↦ (negPow q c : EReal)) F := by
    intro ν ρ L B hρ hnn _ _ _ _ _ _ _ hν
    have hac : ν.toProbabilityMeasure.toMeasure ≪ π := hν ▸ withDensity_absolutelyContinuous _ _
    have he := subunit_ac π hq hq' ν hac
    have hdens : measureDensity ν.toHKMeasure π =ᵐ[π] ρ := by
      filter_upwards [Measure.rnDeriv_withDensity π hρ.ennreal_ofReal] with x hx
      change (ν.toProbabilityMeasure.toMeasure.rnDeriv π x).toReal = ρ x
      rw [hν, hx, ENNReal.toReal_ofReal (hnn x)]
    have hmoment := integral_congr_ae (hdens.mono fun x hx ↦ congrArg (· ^ q) hx)
    have hDf : D ν < ⊤ := he.trans_lt (EReal.coe_lt_top _)
    simp only [F, ite_eq_left hDf, D, he, EReal.toReal_coe, negPow, integral_neg]
    congr 1
    rw [hmoment]
    dsimp [a, π]
    field_simp [hq.ne', (sub_neg.mpr hq').ne]
    ring
  have hnec := shkchar_nec_of_endpoint_geodesics m hK hi hd
    (isEnergyDensity_neg_rpow hq hq'.le).convexOn (isEnergyDensity_neg_rpow hq hq'.le).map_zero
    F hagrees (a*lam) hF
  exact hout ((lmsCondition_negPow_iff hd hq hq' _).mp hnec.2.1).2

/-- For every compact body, normalizing ambient Haar measure by its mass on the body
gives precisely the probability reference in the counterexample. -/
theorem not_convex_uniform {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (m : Measure V)
    [m.IsAddHaarMeasure] {K : Set V} (hK : IsCompact K) (hi : (interior K).Nonempty)
    (hd : 1 ≤ Module.finrank ℝ V) {q : ℝ} (hq : 0 < q) (hq' : q < 1)
    (hout : ¬ QRange (Module.finrank ℝ V) q) (lam : ℝ) :
    let _ := hK.isClosed.completeSpace_coe
    let ref := (m K)⁻¹ • m.comap (Subtype.val : K → V)
    ∃ hp : IsProbabilityMeasure ref, ¬ WeaklyGeodesicallyConvex (@subunit _ _ ref hp q) lam := by
  let _ := hK.isClosed.completeSpace_coe
  let c := (m K)⁻¹
  have hK0 : m K ≠ 0 := (lt_of_lt_of_le (isOpen_interior.measure_pos m hi) (measure_mono interior_subset)).ne'
  have hc : c ≠ 0 := ENNReal.inv_ne_zero.mpr hK.measure_lt_top.ne
  let ref := c • m.comap (Subtype.val : K → V)
  have heq : (c • m).comap (Subtype.val : K → V) = ref := Measure.comap_smul _
  have href : IsProbabilityMeasure ref := by
    constructor
    change c * (m.comap (Subtype.val : K → V)) univ = 1
    rw [(MeasurableEmbedding.subtype_coe hK.measurableSet).comap_apply]
    simpa [c] using (ENNReal.inv_mul_cancel hK0 hK.measure_lt_top.ne)
  let _ : (c • m).IsAddHaarMeasure := Measure.IsAddHaarMeasure.smul m hc (ENNReal.inv_ne_top.mpr hK0)
  let _ : IsProbabilityMeasure ((c • m).comap (Subtype.val : K → V)) := heq ▸ href
  refine ⟨href, ?_⟩
  have h := not_weaklyGeodesicallyConvex_subunit (c • m) hK.isClosed hi hd hq hq' hout lam
  have changeRef (a b : Measure K) (hab : a = b) (ha : IsProbabilityMeasure a)
      (hb : IsProbabilityMeasure b) : @subunit _ _ a ha q = @subunit _ _ b hb q := by
    subst b
    rfl
  rw [changeRef _ _ heq _ href] at h
  exact h

end EVIPaper.Sec4.PowerDivergence
