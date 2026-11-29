module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Inst.Sec2.LMSSufficiency
public import EVIPaper.Inst.Sec3.RadialEnergy
public import EVIPaper.Inst.Sec3.SphericalNecessity
public import EVIPaper.Sec2.SphericalGeodesics
public import EVIPaper.Sec4.BernsteinAtoms
public import EVIPaper.Sec4.Composites
public import EVIPaper.Sec4.CriticalShiftedPowers
public import EVIPaper.Sec4.DimensionTwoExamples
public import EVIPaper.Sec4.Stieltjes
public import EVIPaper.Sec4.ExpSqrtExample
public import EVIPaper.Sec4.EndpointSlopes
public import EVIPaper.Sec4.NonsmoothSecants
public import EVIPaper.Sec4.OneDim
public import EVIPaper.Sec4.ShiftedPowers

/-! codex. Corollary `tr:consequences`(i),(ii) for the relaxed internal energy on finite measures
and its restriction to probabilities. The induced Haar reference covers bounded domains
and the unbounded case with finite slope at zero. -/

@[expose] public section

namespace EVIPaper.Sec4

open MeasureTheory Set
open EVIPaper.Sec2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The relaxed energy on a nonempty closed subdomain has all six properties used by the
Section 4 examples in positive ambient dimension, including lower semicontinuity, LMS
sufficiency and radial growth. The interface records its dimension hypothesis. -/
theorem isInternalEnergy_relaxedEnergy_subdomain (m : Measure V) [m.IsAddHaarMeasure]
    {Ω : Set V} [Nonempty Ω] (hΩ : IsClosed Ω) (hd : 0 < Module.finrank ℝ V)
    {F : ℝ → ℝ} (hF : IsEnergyDensity F)
    (hdom : IsFiniteMeasure (m.comap (Subtype.val : Ω → V)) ∨ slopeZero F ≠ ⊥) :
    letI := hΩ.completeSpace_coe
    letI := sigmaFinite_subdomainReference hΩ.measurableSet m
    IsInternalEnergy (SHKMeasure.sphere (X := Ω)) (Module.finrank ℝ V) F
      (fun μ ↦ relaxedEnergy F hF (m.comap Subtype.val) μ
        (rayEnergy_negative_ne_top _ hF hdom μ)) := by
  let _ := hΩ.completeSpace_coe
  let _ := sigmaFinite_subdomainReference hΩ.measurableSet m
  let ref := m.comap (Subtype.val : Ω → V)
  refine ⟨hF, hd, ?_, fun μ ↦ relaxedEnergy_ne_bot F hF ref μ _,
    lmsSufficiency_relaxedEnergy_subdomain m hΩ hF hdom, ?_⟩
  · rcases hdom with hfinite | hzero
    · let _ : IsFiniteMeasure ref := hfinite
      exact LSC.lowerSemicontinuous_relaxedEnergy_hk_finite ref hF
    · exact (LSC.lowerSemicontinuous_relaxedEnergy_hk_shk_of_slopeZero_ne_bot ref
        (subdomainReference_closedBall_ne_top m hΩ) hF hzero).1
  · intro L hL
    exact Sec3.radialGrowthBound_relaxedEnergy hF ref hL (rayEnergy_negative_ne_top ref hF hdom)

/-- Corollary `tr:consequences`(i),(ii) on the actual HK and SHK spaces. Every real upper bound
for the recession slope gives a transfer estimate. A probability on any SHK geodesic
supplies the nonemptiness needed to invoke the sphere transfer. This declaration uses
the positive-dimensional `IsInternalEnergy` interface. In dimension zero, the HK ray and
the singleton sphere are covered in `Sec2/ZeroDimensionalConvexity.lean`. (codex) -/
theorem tr_consequences_relaxedEnergy (m : Measure V) [m.IsAddHaarMeasure]
    {Ω : Set V} (hΩ : IsClosed Ω) (hd : 0 < Module.finrank ℝ V) {F : ℝ → ℝ} (hF : IsEnergyDensity F)
    (hdom : IsFiniteMeasure (m.comap (Subtype.val : Ω → V)) ∨ slopeZero F ≠ ⊥)
    {lam : ℝ} (hLMS : LMSCondition (Module.finrank ℝ V) lam F) :
    letI := hΩ.completeSpace_coe
    letI := sigmaFinite_subdomainReference hΩ.measurableSet m
    let φ := fun μ : HKMeasure Ω ↦
      relaxedEnergy F hF (m.comap Subtype.val) μ (rayEnergy_negative_ne_top _ hF hdom μ)
    StronglyGeodesicallyConvex φ lam ∧ ∀ L : ℝ, slopeInf F ≤ (L : EReal) →
      StronglyGeodesicallyConvex (fun ν : SHKMeasure Ω ↦ φ ν.toHKMeasure) (lam - 2 * L) := by
  let _ := hΩ.completeSpace_coe
  let _ := sigmaFinite_subdomainReference hΩ.measurableSet m
  refine ⟨lmsSufficiency_relaxedEnergy_subdomain m hΩ hF hdom lam hF hd hLMS, ?_⟩
  intro L hL γ hγ h₀ h₁
  have : Nonempty Ω := SHKMeasure.nonempty_iff.mp ⟨γ 0⟩
  exact (tr_consequences (isInternalEnergy_relaxedEnergy_subdomain m hΩ hd hF hdom) hLMS).2
    L hL γ hγ h₀ h₁

/-- The HK constant is `lam` and the SHK constant is `lam - 2 * (slopeInf F).toReal`
on a positive-dimensional subdomain when the recession slope is finite. (codex) -/
theorem tr_consequences_relaxedEnergy_of_slopeInf_ne_top (m : Measure V) [m.IsAddHaarMeasure]
    {Ω : Set V} (hΩ : IsClosed Ω) (hd : 0 < Module.finrank ℝ V) {F : ℝ → ℝ} (hF : IsEnergyDensity F)
    (hdom : IsFiniteMeasure (m.comap (Subtype.val : Ω → V)) ∨ slopeZero F ≠ ⊥)
    {lam : ℝ} (hLMS : LMSCondition (Module.finrank ℝ V) lam F) (hinf : slopeInf F ≠ ⊤) :
    letI := hΩ.completeSpace_coe
    letI := sigmaFinite_subdomainReference hΩ.measurableSet m
    let φ := fun μ : HKMeasure Ω ↦
      relaxedEnergy F hF (m.comap Subtype.val) μ (rayEnergy_negative_ne_top _ hF hdom μ)
    StronglyGeodesicallyConvex φ lam ∧
      StronglyGeodesicallyConvex (fun ν : SHKMeasure Ω ↦ φ ν.toHKMeasure)
        (lam - 2 * (slopeInf F).toReal) := by
  let _ := hΩ.completeSpace_coe
  let _ := sigmaFinite_subdomainReference hΩ.measurableSet m
  have h := tr_consequences_relaxedEnergy m hΩ hd hF hdom hLMS
  exact ⟨h.1, h.2 _ (EReal.le_coe_toReal hinf)⟩

/-- Theorem 4.8 of antigravity's A1. Weak and strong SHK convexity, weak and strong
HK convexity at the shifted rate with finite recession slope, and the scalar LMS
criterion with finite recession slope are equivalent on the actual measure spaces. -/
theorem shkchar_tfae_relaxedEnergy (m : Measure V) [m.IsAddHaarMeasure] {Ω : Set V}
    (hΩ : IsClosed Ω) (hc : Convex ℝ Ω) (hi : (interior Ω).Nonempty) (hd : 1 ≤ Module.finrank ℝ V)
    {F : ℝ → ℝ} (hF : IsEnergyDensity F)
    (hdom : IsFiniteMeasure (m.comap (Subtype.val : Ω → V)) ∨ slopeZero F ≠ ⊥) (lam : ℝ) :
    letI := hΩ.completeSpace_coe
    letI := sigmaFinite_subdomainReference hΩ.measurableSet m
    let Φ := fun μ : HKMeasure Ω ↦ relaxedEnergy F hF (m.comap Subtype.val) μ
      (rayEnergy_negative_ne_top _ hF hdom μ)
    let Ψ := fun ν : SHKMeasure Ω ↦ Φ ν.toHKMeasure
    let Λ := lam + 2 * (slopeInf F).toReal
    List.TFAE [WeaklyGeodesicallyConvex Ψ lam, StronglyGeodesicallyConvex Ψ lam,
      slopeInf F < ⊤ ∧ WeaklyGeodesicallyConvex Φ Λ,
      slopeInf F < ⊤ ∧ StronglyGeodesicallyConvex Φ Λ,
      slopeInf F < ⊤ ∧ LMSCondition (Module.finrank ℝ V) Λ F] := by
  let _ := hΩ.completeSpace_coe
  let _ := sigmaFinite_subdomainReference hΩ.measurableSet m
  let : GeodesicSpace (SHKMeasure Ω) := shk_geodesicSpace_closed_convex hΩ hc
  let : GeodesicSpace (HKMeasure Ω) := hk_geodesicSpace_closed_convex hΩ hc
  intro Φ Ψ Λ
  tfae_have 1 → 5 := by
    intro hw
    obtain ⟨hrec, hLMS, _⟩ := shkchar_nec_relaxedEnergy m hΩ hi hd hF hdom lam hw
    exact ⟨hrec, hLMS⟩
  tfae_have 3 → 5 := fun ⟨hrec, hw⟩ ↦ ⟨hrec,
    (hkchar_nec m hΩ hi hd hF.convexOn hF.map_zero Φ
      (relaxedEnergy_agreesOnInteriorDensities m hΩ hF hdom (Ioi 0)) Λ hw).1⟩
  have transfer (hrec : slopeInf F < ⊤) (hLMS : LMSCondition (Module.finrank ℝ V) Λ F) :
      StronglyGeodesicallyConvex Φ Λ ∧ StronglyGeodesicallyConvex Ψ lam := by
    have h := tr_consequences_relaxedEnergy_of_slopeInf_ne_top m hΩ hd hF hdom hLMS hrec.ne
    exact ⟨h.1, by simpa only [Λ, add_sub_cancel_right] using h.2⟩
  tfae_have 5 → 2 := fun ⟨hrec, hLMS⟩ ↦ (transfer hrec hLMS).2
  tfae_have 5 → 4 := fun ⟨hrec, hLMS⟩ ↦ ⟨hrec, (transfer hrec hLMS).1⟩
  tfae_have 2 → 1 := prelim_rem_convexity_i_strong_weak
  tfae_have 4 → 3 := fun ⟨hrec, hs⟩ ↦ ⟨hrec, prelim_rem_convexity_i_strong_weak hs⟩
  tfae_finish

/-- The rational kernel has strong convexity constant `-2` on both actual measure spaces.
Its finite initial slope supplies the energy guard on arbitrary closed subdomains. -/
theorem ex_kernel_relaxedEnergy (m : Measure V) [m.IsAddHaarMeasure] {Ω : Set V}
    (hΩ : IsClosed Ω) (hd : 0 < Module.finrank ℝ V) :
    letI := hΩ.completeSpace_coe
    letI := sigmaFinite_subdomainReference hΩ.measurableSet m
    let F := kernel (Module.finrank ℝ V)
    let hF := isEnergyDensity_kernel hd.ne'
    let hzero := (slopeZero_kernel hd.ne').trans_ne (EReal.coe_ne_bot _)
    let ref := m.comap (Subtype.val : Ω → V)
    let φ := fun μ : HKMeasure Ω ↦ relaxedEnergy F hF ref μ
      (energyNegative_ne_top_of_slopeZero_ne_bot F hF.map_zero ref μ hzero)
    StronglyGeodesicallyConvex φ (-2) ∧
      StronglyGeodesicallyConvex (fun ν : SHKMeasure Ω ↦ φ ν.toHKMeasure) (-2) := by
  let _ := hΩ.completeSpace_coe
  let _ := sigmaFinite_subdomainReference hΩ.measurableSet m
  have hzero := (slopeZero_kernel hd.ne').trans_ne (EReal.coe_ne_bot _)
  have h := tr_consequences_relaxedEnergy m hΩ hd (isEnergyDensity_kernel hd.ne') (.inr hzero)
    (ex_kernel hd.ne')
  refine ⟨h.1, ?_⟩
  simpa only [mul_zero, sub_zero] using h.2 0 (by rw [slopeInf_kernel hd.ne'])

/-- For a finite mixing measure on positive scales the Bernstein energy has HK constant
`-2 * (β + σ.real univ)` and SHK constant `-2 * σ.real univ`. The result holds for every real drift.
Nonnegative drift gives the complete Bernstein representation in the manuscript. -/
theorem ex_bernstein_relaxedEnergy (m : Measure V) [m.IsAddHaarMeasure] {Ω : Set V}
    (hΩ : IsClosed Ω) (hd : 0 < Module.finrank ℝ V) (σ : Measure ℝ) [IsFiniteMeasure σ]
    (hσ : ∀ᵐ b ∂σ, 0 < b) (β : ℝ) :
    letI := hΩ.completeSpace_coe
    letI := sigmaFinite_subdomainReference hΩ.measurableSet m
    let F := bernstein (Module.finrank ℝ V) β σ
    let hF := isEnergyDensity_bernstein hd.ne' hσ β
    let hzero := (slopeZero_bernstein hd.ne' hσ β).trans_ne (EReal.coe_ne_bot _)
    let ref := m.comap (Subtype.val : Ω → V)
    let φ := fun μ : HKMeasure Ω ↦ relaxedEnergy F hF ref μ
      (energyNegative_ne_top_of_slopeZero_ne_bot F hF.map_zero ref μ hzero)
    StronglyGeodesicallyConvex φ (-2 * (β + σ.real univ)) ∧
      StronglyGeodesicallyConvex (fun ν : SHKMeasure Ω ↦ φ ν.toHKMeasure) (-2 * σ.real univ) := by
  let _ := hΩ.completeSpace_coe
  let _ := sigmaFinite_subdomainReference hΩ.measurableSet m
  have hzero := (slopeZero_bernstein hd.ne' hσ β).trans_ne (EReal.coe_ne_bot _)
  have h := tr_consequences_relaxedEnergy m hΩ hd (isEnergyDensity_bernstein hd.ne' hσ β)
    (.inr hzero) (lmsCondition_bernstein hd.ne' hσ β)
  refine ⟨h.1, ?_⟩
  have hshk := h.2 (-β) (by rw [slopeInf_bernstein hd.ne' hσ β])
  convert hshk using 1
  ring

/-- The three inequalities in the reduced criterion suffice for an admissible density.
In particular, convexity and normalization supply the sign of `Rq` at every positive density. -/
theorem ex_reduced_relaxedEnergy (m : Measure V) [m.IsAddHaarMeasure] {Ω : Set V}
    (hΩ : IsClosed Ω) (hd : 0 < Module.finrank ℝ V) {F F₁ F₂ : ℝ → ℝ} (hF : IsEnergyDensity F)
    (hdom : IsFiniteMeasure (m.comap (Subtype.val : Ω → V)) ∨ slopeZero F ≠ ⊥)
    (h₁ : ∀ c, 0 < c → HasDerivAt F (F₁ c) c) (h₂ : ∀ c, 0 < c → HasDerivAt F₁ (F₂ c) c)
    {lam : ℝ} (hthree : ∀ c, 0 < c → 0 ≤ Qq (Module.finrank ℝ V) F F₁ F₂ c ∧
      0 ≤ Fq (Module.finrank ℝ V) lam F F₁ F₂ c ∧ 0 ≤ Tq lam F₁ F₂ c) :
    letI := hΩ.completeSpace_coe
    letI := sigmaFinite_subdomainReference hΩ.measurableSet m
    let ref := m.comap (Subtype.val : Ω → V)
    let φ := fun μ : HKMeasure Ω ↦
      relaxedEnergy F hF ref μ (rayEnergy_negative_ne_top ref hF hdom μ)
    StronglyGeodesicallyConvex φ lam ∧ ∀ L : ℝ, slopeInf F ≤ (L : EReal) →
      StronglyGeodesicallyConvex (fun ν : SHKMeasure Ω ↦ φ ν.toHKMeasure) (lam - 2 * L) :=
  tr_consequences_relaxedEnergy m hΩ hd hF hdom
    ((ex_reduced_iff_of_convex hd.ne' hF.convexOn hF.map_zero h₁ h₂).mpr hthree)

/-- The sufficient differential criterion at the finite initial slope gives HK constant
`2 * e₀` and, for finite recession, SHK constant `2 * (e₀ - e∞)`. -/
theorem ex_Kd_relaxedEnergy (m : Measure V) [m.IsAddHaarMeasure] {Ω : Set V}
    (hΩ : IsClosed Ω) (hd : 0 < Module.finrank ℝ V) {F F₁ F₂ : ℝ → ℝ} (hF : IsEnergyDensity F)
    (hzero : slopeZero F ≠ ⊥) (h₁ : ∀ c, 0 < c → HasDerivAt F (F₁ c) c)
    (h₂ : ∀ c, 0 < c → HasDerivAt F₁ (F₂ c) c)
    (hK : ∀ c, 0 < c → (3 * (Module.finrank ℝ V : ℝ) - 2) /
      (2 * ((Module.finrank ℝ V : ℝ) + 2)) * Rq F F₁ c ≤ Aq F₂ c) :
    letI := hΩ.completeSpace_coe
    letI := sigmaFinite_subdomainReference hΩ.measurableSet m
    let ref := m.comap (Subtype.val : Ω → V)
    let φ := fun μ : HKMeasure Ω ↦ relaxedEnergy F hF ref μ
      (energyNegative_ne_top_of_slopeZero_ne_bot F hF.map_zero ref μ hzero)
    StronglyGeodesicallyConvex φ (2 * (slopeZero F).toReal) ∧ (slopeInf F ≠ ⊤ →
      StronglyGeodesicallyConvex (fun ν : SHKMeasure Ω ↦ φ ν.toHKMeasure)
        (2 * ((slopeZero F).toReal - (slopeInf F).toReal))) := by
  let _ := hΩ.completeSpace_coe
  let _ := sigmaFinite_subdomainReference hΩ.measurableSet m
  have hLMS := ex_Kd hd.ne' h₁ h₂ (fun _ hc ↦ Rq_nonneg_of_convexOn hF.convexOn hF.map_zero h₁ hc)
    (EReal.coe_toReal_le hzero) hK
  obtain ⟨hHK, hSHK⟩ := tr_consequences_relaxedEnergy m hΩ hd hF (.inr hzero) hLMS
  refine ⟨hHK, fun hinf ↦ ?_⟩
  simpa only [mul_sub] using hSHK _ (EReal.le_coe_toReal hinf)

/-! codex. Attained convexity constants for the remaining Section 4 families. -/

/-- The negative arctangent has HK and SHK constant `-2` in dimension one. -/
theorem ex_d1_arctan_relaxedEnergy (m : Measure V) [m.IsAddHaarMeasure] {Ω : Set V}
    (hΩ : IsClosed Ω) (hd : Module.finrank ℝ V = 1) :
    letI := hΩ.completeSpace_coe
    letI := sigmaFinite_subdomainReference hΩ.measurableSet m
    let ref := m.comap (Subtype.val : Ω → V)
    let hzero := slopeZero_arcE.trans_ne (EReal.coe_ne_bot _)
    let φ := fun μ : HKMeasure Ω ↦ relaxedEnergy arcE isEnergyDensity_arcE ref μ
      (energyNegative_ne_top_of_slopeZero_ne_bot _ isEnergyDensity_arcE.map_zero ref μ hzero)
    StronglyGeodesicallyConvex φ (-2) ∧
      StronglyGeodesicallyConvex (fun ν : SHKMeasure Ω ↦ φ ν.toHKMeasure) (-2) := by
  let _ := hΩ.completeSpace_coe
  let _ := sigmaFinite_subdomainReference hΩ.measurableSet m
  have h := tr_consequences_relaxedEnergy m hΩ (by omega) isEnergyDensity_arcE
    (.inr (slopeZero_arcE.trans_ne (EReal.coe_ne_bot _))) (by simpa only [hd] using ex_d1_arctan)
  exact ⟨h.1, by simpa only [mul_zero, sub_zero] using h.2 0 (by rw [slopeInf_arcE])⟩

/-- The density `sqrt (1+c²) - 1` has HK constant zero and SHK constant `-2` in dimension one. -/
theorem ex_d1_sqrt_relaxedEnergy (m : Measure V) [m.IsAddHaarMeasure] {Ω : Set V}
    (hΩ : IsClosed Ω) (hd : Module.finrank ℝ V = 1) :
    letI := hΩ.completeSpace_coe
    letI := sigmaFinite_subdomainReference hΩ.measurableSet m
    let ref := m.comap (Subtype.val : Ω → V)
    let hzero := slopeZero_sqE.trans_ne (EReal.coe_ne_bot _)
    let φ := fun μ : HKMeasure Ω ↦ relaxedEnergy sqE isEnergyDensity_sqE ref μ
      (energyNegative_ne_top_of_slopeZero_ne_bot _ isEnergyDensity_sqE.map_zero ref μ hzero)
    StronglyGeodesicallyConvex φ 0 ∧
      StronglyGeodesicallyConvex (fun ν : SHKMeasure Ω ↦ φ ν.toHKMeasure) (-2) := by
  let _ := hΩ.completeSpace_coe
  let _ := sigmaFinite_subdomainReference hΩ.measurableSet m
  have h := tr_consequences_relaxedEnergy m hΩ (by omega) isEnergyDensity_sqE
    (.inr (slopeZero_sqE.trans_ne (EReal.coe_ne_bot _))) (by simpa only [hd] using ex_d1_sqrt)
  exact ⟨h.1, by simpa only [mul_one, zero_sub] using h.2 1 (by rw [slopeInf_sqE])⟩

/-- Both measure spaces attain the sufficient shifted-power rate above `(d-1)/d`, and the
rate `-2q` at or above `qd d`. In dimension one `-2q` holds for every `0 < q < 1`. -/
theorem ex_shifted_relaxedEnergy (m : Measure V) [m.IsAddHaarMeasure] {Ω : Set V}
    (hΩ : IsClosed Ω) (hd : 0 < Module.finrank ℝ V) {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) :
    letI := hΩ.completeSpace_coe
    letI := sigmaFinite_subdomainReference hΩ.measurableSet m
    let d := Module.finrank ℝ V
    let ref := m.comap (Subtype.val : Ω → V)
    let hF := isEnergyDensity_shifted hq₀.le hq₁.le
    let hzero := (slopeZero_shifted hq₀.le hq₁.le).trans_ne (EReal.coe_ne_bot _)
    let φ := fun μ : HKMeasure Ω ↦ relaxedEnergy (shifted q) hF ref μ
      (energyNegative_ne_top_of_slopeZero_ne_bot _ hF.map_zero ref μ hzero)
    let both := fun k : ℝ ↦ StronglyGeodesicallyConvex φ k ∧
      StronglyGeodesicallyConvex (fun ν : SHKMeasure Ω ↦ φ ν.toHKMeasure) k
    (((d : ℝ) - 1) / d < q → both (-2 * Lstar d q)) ∧
      (qd d ≤ q → both (-2 * q)) ∧ (d = 1 → both (-2 * q)) := by
  let _ := hΩ.completeSpace_coe
  let _ := sigmaFinite_subdomainReference hΩ.measurableSet m
  intro d ref hF hzero φ both
  have rates {k : ℝ} (hLMS : LMSCondition d k (shifted q)) : both k := by
    have h := tr_consequences_relaxedEnergy m hΩ hd hF (.inr hzero) hLMS
    exact ⟨h.1, by simpa only [mul_zero, sub_zero] using h.2 0 (by rw [slopeInf_shifted hq₀.le hq₁])⟩
  exact ⟨fun hg ↦ rates (ex_shifted_a hd.ne' hg hq₁), fun hq ↦ rates (ex_shifted_b hd.ne' hq hq₁),
    fun hdim ↦ rates (by rw [hdim]; exact ex_shifted_c hq₀ hq₁)⟩

/-- In dimension two, convex Lipschitz `G(s) = F(s²)/s` gives the HK constant
`2 inf G′` and the SHK constant `2 (inf G′ - sup G′)`, with slopes taken over `s > 0`. -/
theorem ex_d2_relaxedEnergy (m : Measure V) [m.IsAddHaarMeasure] {Ω : Set V}
    (hΩ : IsClosed Ω) (hd : Module.finrank ℝ V = 2) {F F₁ F₂ : ℝ → ℝ} (hF : IsEnergyDensity F)
    (hdom : IsFiniteMeasure (m.comap (Subtype.val : Ω → V)) ∨ slopeZero F ≠ ⊥)
    (h₁ : ∀ c, 0 < c → HasDerivAt F (F₁ c) c) (h₂ : ∀ c, 0 < c → HasDerivAt F₁ (F₂ c) c)
    (hconv : ConvexOn ℝ (Ioi 0) (Gof2 F)) {K : NNReal} (hLip : LipschitzOnWith K (Gof2 F) (Ioi 0)) :
    letI := hΩ.completeSpace_coe
    letI := sigmaFinite_subdomainReference hΩ.measurableSet m
    let S := G1of2 F F₁ '' Ioi 0
    let ref := m.comap (Subtype.val : Ω → V)
    let φ := fun μ : HKMeasure Ω ↦ relaxedEnergy F hF ref μ (rayEnergy_negative_ne_top ref hF hdom μ)
    StronglyGeodesicallyConvex φ (2 * sInf S) ∧
      StronglyGeodesicallyConvex (fun ν : SHKMeasure Ω ↦ φ ν.toHKMeasure) (2 * (sInf S - sSup S)) := by
  let _ := hΩ.completeSpace_coe
  let _ := sigmaFinite_subdomainReference hΩ.measurableSet m
  intro S ref φ
  have hLMS : LMSCondition (Module.finrank ℝ V) (2 * sInf S) F := by
    rw [hd]
    exact (ex_d2_greatest_lms hF h₁ h₂ hconv (G1of2_bdd_of_lipschitzOn h₁ hLip).1).1
  have hrec := (ex_d2_lipschitz_endpoints hF h₁ hconv hLip).2.2
  have h := tr_consequences_relaxedEnergy m hΩ (by omega) hF hdom hLMS
  exact ⟨h.1, by simpa only [mul_sub] using h.2 _ hrec.le⟩

open Filter in
open scoped Topology in
/-- The finite derivative limits give strong geodesic convexity on both measure
spaces. The supplied SHK constant is zero exactly for the square-root affine family. -/
theorem ex_d2_relaxedEnergy_endpoints (m : Measure V) [m.IsAddHaarMeasure] {Ω : Set V}
    (hΩ : IsClosed Ω) (hd : Module.finrank ℝ V = 2) {F F₁ F₂ : ℝ → ℝ} (hF : IsEnergyDensity F)
    (hdom : IsFiniteMeasure (m.comap (Subtype.val : Ω → V)) ∨ slopeZero F ≠ ⊥)
    (h₁ : ∀ c, 0 < c → HasDerivAt F (F₁ c) c) (h₂ : ∀ c, 0 < c → HasDerivAt F₁ (F₂ c) c)
    (hc : ConvexOn ℝ (Ioi 0) (Gof2 F)) {K : NNReal} (hLip : LipschitzOnWith K (Gof2 F) (Ioi 0)) :
    letI := hΩ.completeSpace_coe
    letI := sigmaFinite_subdomainReference hΩ.measurableSet m
    let ref := m.comap (Subtype.val : Ω → V)
    let φ := fun μ : HKMeasure Ω ↦ relaxedEnergy F hF ref μ (rayEnergy_negative_ne_top ref hF hdom μ)
    ∃ lo hi : ℝ, Tendsto (G1of2 F F₁) (𝓝[>] 0) (𝓝 lo) ∧
      Tendsto (G1of2 F F₁) atTop (𝓝 hi) ∧ slopeInf F = (hi : EReal) ∧
      StronglyGeodesicallyConvex φ (2 * lo) ∧
      StronglyGeodesicallyConvex (fun ν : SHKMeasure Ω ↦ φ ν.toHKMeasure) (2 * (lo - hi)) ∧
      (2 * (lo - hi) = 0 ↔ ∃ α β : ℝ, 0 ≤ α ∧ ∀ c, 0 ≤ c → F c = -α * Real.sqrt c + β * c) := by
  let _ := hΩ.completeSpace_coe
  let _ := sigmaFinite_subdomainReference hΩ.measurableSet m
  intro ref φ
  obtain ⟨hlo, hhi, hrec⟩ := ex_d2_lipschitz_endpoints hF h₁ hc hLip
  obtain ⟨hHK, hSHK⟩ := ex_d2_relaxedEnergy m hΩ hd hF hdom h₁ h₂ hc hLip
  exact ⟨_, _, hlo, hhi, hrec, hHK, hSHK, ex_d2_zero_iff_sqrt_density hF h₁ hLip⟩

/-- A finite positive mixture of dilations has HK constant `Λ |σ|` and SHK constant
`(Λ - 2 e∞) |σ|`. The statement includes zero mixing mass and a single positive scale. -/
theorem ex_mixture_relaxedEnergy (m : Measure V) [m.IsAddHaarMeasure] {Ω : Set V}
    (hΩ : IsClosed Ω) (hd : 0 < Module.finrank ℝ V) {F : ℝ → ℝ} (hF : IsEnergyDensity F)
    {Λ : ℝ} (hLMS : LMSCondition (Module.finrank ℝ V) Λ F)
    (hzero : slopeZero F ≠ ⊥) (hinf : slopeInf F ≠ ⊤)
    (σ : Measure ℝ) [IsFiniteMeasure σ] (hσ : ∀ᵐ a ∂σ, 0 < a) :
    letI := hΩ.completeSpace_coe
    letI := sigmaFinite_subdomainReference hΩ.measurableSet m
    let H := ex_mixture_paper hd hLMS hF (EReal.coe_toReal_le hzero) (EReal.le_coe_toReal hinf) hσ
    let Fσ := mixture σ (fun a ↦ dilation a F)
    let ref := m.comap (Subtype.val : Ω → V)
    let hσzero := (lt_of_lt_of_le (EReal.bot_lt_coe _) H.2.2.1).ne'
    let φ := fun μ : HKMeasure Ω ↦ relaxedEnergy Fσ H.1 ref μ
      (energyNegative_ne_top_of_slopeZero_ne_bot _ H.1.map_zero ref μ hσzero)
    StronglyGeodesicallyConvex φ (Λ * σ.real univ) ∧
      StronglyGeodesicallyConvex (fun ν : SHKMeasure Ω ↦ φ ν.toHKMeasure)
        ((Λ - 2 * (slopeInf F).toReal) * σ.real univ) := by
  let _ := hΩ.completeSpace_coe
  let _ := sigmaFinite_subdomainReference hΩ.measurableSet m
  intro H Fσ ref hσzero φ
  have h := tr_consequences_relaxedEnergy m hΩ hd H.1 (.inr hσzero) H.2.1
  refine ⟨h.1, ?_⟩
  convert h.2 _ H.2.2.2 using 1
  ring

end EVIPaper.Sec4

/-! codex. Printed densities and sharp sphere constants in Example 4.13(b–d). -/

namespace EVIPaper.Sec4

open MeasureTheory Set Sec2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] (m : Measure V) [m.IsAddHaarMeasure] {Ω : Set V}

/-- The conclusions of Example 4.13 for the printed density F. The rate holds
along every HK and SHK geodesic on the closed subdomain. Sharpness on SHK uses
a compact convex body with nonempty interior and diameter greater than π/2. -/
def BernsteinExampleRates (hΩ : IsClosed Ω) (F : ℝ → ℝ) (hkRate shkRate : ℝ) : Prop :=
  letI := hΩ.completeSpace_coe
  letI := sigmaFinite_subdomainReference hΩ.measurableSet m
  ∃ (hF : IsEnergyDensity F) (hz : slopeZero F ≠ ⊥),
    let ref := m.comap (Subtype.val : Ω → V)
    let φ := fun μ : HKMeasure Ω ↦ relaxedEnergy F hF ref μ
      (energyNegative_ne_top_of_slopeZero_ne_bot F hF.map_zero ref μ hz)
    StronglyGeodesicallyConvex φ hkRate ∧
      StronglyGeodesicallyConvex (fun ν : SHKMeasure Ω ↦ φ ν.toHKMeasure) shkRate ∧
      (IsCompact Ω → Convex ℝ Ω → (interior Ω).Nonempty → Real.pi / 2 < Metric.diam Ω →
        ∀ l > shkRate, ¬ WeaklyGeodesicallyConvex (fun ν : SHKMeasure Ω ↦ φ ν.toHKMeasure) l)

/-- A Bernstein representation on [0,∞) with drift β gives the strong rates
and the obstruction to larger weak sphere rates for the represented density. -/
theorem bernsteinExampleRates_of_eqOn (hΩ : IsClosed Ω) (hd : 0 < Module.finrank ℝ V)
    {σ : Measure ℝ} [IsFiniteMeasure σ] (hσ : ∀ᵐ b ∂σ, 0 < b) {M : ℝ}
    (hM : σ.real univ = M) {β : ℝ} {F : ℝ → ℝ}
    (heq : EqOn (bernstein (Module.finrank ℝ V) β σ) F (Ici 0)) :
    BernsteinExampleRates m hΩ F (-2 * (β + M)) (-2 * M) := by
  let n := Module.finrank ℝ V
  have hB := isEnergyDensity_bernstein hd.ne' hσ β
  have hF : IsEnergyDensity F := ⟨hB.convexOn.congr heq,
    (heq (mem_Ici.mpr le_rfl)).symm.trans hB.map_zero,
    hB.continuousWithinAt_zero.congr_of_mem (fun x hx ↦ (heq hx).symm) (mem_Ici.mpr le_rfl)⟩
  have hquot (c : Ioi (0 : ℝ)) :
      ((F c / c : ℝ) : EReal) = ((bernstein n β σ c / c : ℝ) : EReal) := by
    rw [heq (x := (c : ℝ)) (mem_Ici.mpr c.property.le)]
  have hzero : slopeZero F = ((-(β + M) : ℝ) : EReal) := by
    calc slopeZero F = slopeZero (bernstein n β σ) := congrArg iInf (funext hquot)
         _ = _ := by simpa [n, hM] using slopeZero_bernstein hd.ne' hσ β
  have hinf : slopeInf F = ((-β : ℝ) : EReal) := by
    calc slopeInf F = slopeInf (bernstein n β σ) := congrArg iSup (funext hquot)
         _ = _ := slopeInf_bernstein hd.ne' hσ β
  have hz := hzero.trans_ne (EReal.coe_ne_bot _)
  have hLMS := lmsCondition_congr_density (lmsCondition_bernstein hd.ne' hσ β)
    (fun _ hc ↦ heq (mem_Ici.mpr hc.le))
  rw [hM] at hLMS
  let _ := hΩ.completeSpace_coe
  let _ := sigmaFinite_subdomainReference hΩ.measurableSet m
  obtain ⟨hhk, hshk⟩ := tr_consequences_relaxedEnergy m hΩ hd hF (.inr hz) hLMS
  refine ⟨hF, hz, hhk, ?_, ?_⟩
  · have hrate : -2 * (β + M) - 2 * -β = -2 * M := by ring
    simpa only [hrate] using hshk (-β) hinf.le
  · intro _ _ hopen _ l hl hw
    have hbound := (shkchar_nec_relaxedEnergy m hΩ hopen hd hF (.inr hz) l hw).2.2
      (-(β + M)) hzero.symm
    rw [hinf, EReal.toReal_coe] at hbound
    linarith

/-- Adding the drift −βc to any of the zero-drift formulas changes the HK
rate by −2β and preserves the sharp SHK rate. -/
theorem bernsteinExampleRates_add_drift (hΩ : IsClosed Ω) (hd : 0 < Module.finrank ℝ V)
    {σ : Measure ℝ} [IsFiniteMeasure σ] (hσ : ∀ᵐ b ∂σ, 0 < b) {M : ℝ}
    (hM : σ.real univ = M) {F : ℝ → ℝ}
    (heq : EqOn (bernstein (Module.finrank ℝ V) 0 σ) F (Ici 0)) (β : ℝ) :
    BernsteinExampleRates m hΩ (fun c ↦ -β * c + F c) (-2 * (β + M)) (-2 * M) := by
  apply bernsteinExampleRates_of_eqOn m hΩ hd hσ hM
  intro c hc
  change bernstein (Module.finrank ℝ V) β σ c = -β * c + F c
  rw [← heq hc]
  simp [bernstein]

/-- Example 4.13(b), with its sharp sphere rate −2. -/
theorem ex_bern_log_rates (hΩ : IsClosed Ω) (hd : 0 < Module.finrank ℝ V) :
    let d : ℝ := Module.finrank ℝ V
    BernsteinExampleRates m hΩ (fun c ↦ -(c ^ ((d - 1) / d) * Real.log (1 + root d c))) (-2) (-2) := by
  have := Stieltjes.isFiniteMeasure_stieltjesLogMeasure
  simpa only [zero_add, mul_one] using bernsteinExampleRates_of_eqOn m hΩ hd
    Stieltjes.ae_pos_stieltjesLogMeasure Stieltjes.stieltjesLogMeasure_real_univ
    (fun _ hc ↦ Stieltjes.bernstein_stieltjesLogMeasure hd.ne' hc)

/-- Example 4.13(c), with its sharp sphere rate −2q for 0 < q < 1. -/
theorem ex_bern_power_rates (hΩ : IsClosed Ω) (hd : 0 < Module.finrank ℝ V)
    {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) :
    let d : ℝ := Module.finrank ℝ V
    BernsteinExampleRates m hΩ (fun c ↦ c ^ ((d - 1) / d) * (1 - (1 + root d c) ^ q)) (-2 * q) (-2 * q) := by
  have := Stieltjes.isFiniteMeasure_stieltjesPowerMeasure hq₀ hq₁
  simpa only [zero_add] using bernsteinExampleRates_of_eqOn m hΩ hd (Stieltjes.ae_pos_stieltjesPowerMeasure q)
    (Stieltjes.stieltjesPowerMeasure_real_univ hq₀ hq₁)
    (fun _ hc ↦ Stieltjes.bernstein_stieltjesPowerMeasure hd.ne' hq₀ hq₁ hc)

/-- Example 4.13(d), including zero weights, coincident scales and the empty sum. -/
theorem ex_bern_atomic_rates (hΩ : IsClosed Ω) (hd : 0 < Module.finrank ℝ V)
    {ι : Type*} [Fintype ι] {α b : ι → ℝ} (hα : ∀ i, 0 ≤ α i) (hb : ∀ i, 0 < b i) :
    BernsteinExampleRates m hΩ
      (fun c ↦ -(∑ i, α i * b i * c / (b i + root (Module.finrank ℝ V) c)))
      (-2 * ∑ i, α i) (-2 * ∑ i, α i) := by
  simpa only [zero_add] using bernsteinExampleRates_of_eqOn m hΩ hd (ae_pos_bernsteinAtoms α hb)
    (bernsteinAtoms_real_univ hα b) (fun _ hc ↦ bernstein_atoms_eq hd.ne' hα hb hc)

end EVIPaper.Sec4

namespace EVIPaper.Sec4.NonsmoothSecants

open MeasureTheory Set Sec2

variable {E : ℝ → ℝ}

/-- The two convexity conclusions hold for the actual relaxed energy, with the
finite-reference or finite-lower-slope condition appearing in the transfer theorem. -/
theorem measure_rates {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (m : Measure V) [m.IsAddHaarMeasure] {Ω : Set V} (hΩ : IsClosed Ω)
    (hd : Module.finrank ℝ V = 2) (hE : IsEnergyDensity E)
    (hdom : IsFiniteMeasure (m.comap (Subtype.val : Ω → V)) ∨ slopeZero E ≠ ⊥)
    (hG : ConvexOn ℝ (Ioi 0) (Gof2 E)) {K : NNReal} (hLip : LipschitzOnWith K (Gof2 E) (Ioi 0)) :
    letI := hΩ.completeSpace_coe
    letI := sigmaFinite_subdomainReference hΩ.measurableSet m
    let Q := secants (Gof2 E)
    let φ := fun μ : HKMeasure Ω ↦ relaxedEnergy E hE (m.comap Subtype.val) μ
      (rayEnergy_negative_ne_top _ hE hdom μ)
    StronglyGeodesicallyConvex φ (2 * sInf Q) ∧
      StronglyGeodesicallyConvex (fun ν : SHKMeasure Ω ↦ φ ν.toHKMeasure) (2 * (sInf Q - sSup Q)) := by
  let _ := hΩ.completeSpace_coe
  let _ := sigmaFinite_subdomainReference hΩ.measurableSet m
  intro Q φ
  have hLMS : LMSCondition (Module.finrank ℝ V) (2 * sInf Q) E := hd ▸ (greatest_lms hE hG hLip).1
  have h := tr_consequences_relaxedEnergy m hΩ (by omega) hE hdom hLMS
  exact ⟨h.1, by simpa only [mul_sub] using h.2 _ (recession hE hG hLip).le⟩

end EVIPaper.Sec4.NonsmoothSecants

namespace EVIPaper.Sec4.ExpSqrtExample

open MeasureTheory Set Sec2

/-- Example 4.5(b) for the actual relaxed energy. The rate −2 is valid on every
closed two-dimensional subdomain with its induced Haar reference. A larger weak
sphere rate fails on compact convex bodies with interior and diameter above π/2. -/
theorem measure_rates {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (m : Measure V) [m.IsAddHaarMeasure] {Ω : Set V} (hΩ : IsClosed Ω)
    (hd : Module.finrank ℝ V = 2) :
    letI := hΩ.completeSpace_coe
    letI := sigmaFinite_subdomainReference hΩ.measurableSet m
    let ref := m.comap (Subtype.val : Ω → V)
    let hz := slopeZero_density.trans_ne (EReal.coe_ne_bot _)
    let φ := fun μ : HKMeasure Ω ↦ relaxedEnergy density isEnergyDensity_density ref μ
      (energyNegative_ne_top_of_slopeZero_ne_bot density isEnergyDensity_density.map_zero ref μ hz)
    StronglyGeodesicallyConvex φ (-2) ∧
      StronglyGeodesicallyConvex (fun ν : SHKMeasure Ω ↦ φ ν.toHKMeasure) (-2) ∧
      (IsCompact Ω → Convex ℝ Ω → (interior Ω).Nonempty → Real.pi / 2 < Metric.diam Ω →
        ∀ l > -2, ¬ WeaklyGeodesicallyConvex (fun ν : SHKMeasure Ω ↦ φ ν.toHKMeasure) l) := by
  let _ := hΩ.completeSpace_coe
  let _ := sigmaFinite_subdomainReference hΩ.measurableSet m
  intro ref hz φ
  have hLMS : LMSCondition (Module.finrank ℝ V) (-2) density := hd ▸ lmsCondition_density
  obtain ⟨hhk, hshk⟩ := tr_consequences_relaxedEnergy m hΩ (by omega) isEnergyDensity_density
    (.inr hz) hLMS
  refine ⟨hhk, ?_, ?_⟩
  · simpa only [mul_zero, sub_zero] using hshk 0 slopeInf_density.le
  · intro _ _ hopen _ l hl hw
    have hb := (shkchar_nec_relaxedEnergy m hΩ hopen (by omega) isEnergyDensity_density
      (.inr hz) l hw).2.2 (-1) slopeZero_density.symm
    rw [slopeInf_density, EReal.toReal_coe] at hb
    linarith

end EVIPaper.Sec4.ExpSqrtExample

namespace EVIPaper.Sec4

open MeasureTheory Set Sec2

/-! codex. The optimal-constant clause of antigravity's A1 Theorem 4.8. -/

/-- Extended supremum of the real rates satisfying a condition. -/
noncomputable def convexityRateSup (P : ℝ → Prop) : EReal :=
  sSup (((↑) : ℝ → EReal) '' {k | P k})

private theorem convexityRateSup_congr {P Q : ℝ → Prop} (h : ∀ k, P k ↔ Q k) :
    convexityRateSup P = convexityRateSup Q :=
  congrArg convexityRateSup (funext fun k ↦ propext (h k))

private theorem convexityRateSup_of_empty {P : ℝ → Prop} (h : ¬∃ k, P k) :
    convexityRateSup P = ⊥ := by
  have he : {k | P k} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun k hk ↦ h ⟨k, hk⟩
  simp [convexityRateSup, he]

private theorem convexityRateSup_translate {P Q : ℝ → Prop} (t : ℝ) (h : ∀ k, P k ↔ Q (k + t)) :
    convexityRateSup P = convexityRateSup Q - (t : EReal) := by
  apply le_antisymm
  · apply sSup_le
    rintro _ ⟨k, hk, rfl⟩
    apply (EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot t)) (.inl (EReal.coe_ne_top t))).mpr
    rw [← EReal.coe_add]
    exact le_sSup ⟨k + t, (h k).mp hk, rfl⟩
  · apply (EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot t)) (.inl (EReal.coe_ne_top t))).mpr
    apply sSup_le
    rintro _ ⟨k, hk, rfl⟩
    have hp : P (k - t) := (h (k - t)).mpr (by simpa using hk)
    have hb : ((k - t : ℝ) : EReal) ≤ convexityRateSup P := le_sSup ⟨k - t, hp, rfl⟩
    calc
      (k : EReal) = ((k - t : ℝ) : EReal) + (t : EReal) := by rw [← EReal.coe_add, sub_add_cancel]
      _ ≤ _ := add_le_add hb le_rfl

/-- The optimal SHK rate is the optimal HK rate minus twice the finite recession
slope. Infinite recession or the absence of an LMS rate gives sphere supremum −∞.
The HK supremum agrees with its scalar counterpart. On each space the weak and
strong suprema agree. -/
theorem shkchar_optimal_constants {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (m : Measure V)
    [m.IsAddHaarMeasure] {Ω : Set V} (hΩ : IsClosed Ω) (hc : Convex ℝ Ω)
    (hi : (interior Ω).Nonempty) (hd : 1 ≤ Module.finrank ℝ V) {F : ℝ → ℝ}
    (hF : IsEnergyDensity F)
    (hdom : IsFiniteMeasure (m.comap (Subtype.val : Ω → V)) ∨ slopeZero F ≠ ⊥) :
    letI := hΩ.completeSpace_coe
    letI := sigmaFinite_subdomainReference hΩ.measurableSet m
    let Φ := fun μ : HKMeasure Ω ↦ relaxedEnergy F hF (m.comap Subtype.val) μ
      (rayEnergy_negative_ne_top _ hF hdom μ)
    let Ψ := fun ν : SHKMeasure Ω ↦ Φ ν.toHKMeasure
    let hkBest := convexityRateSup (WeaklyGeodesicallyConvex Φ)
    let shkBest := convexityRateSup (WeaklyGeodesicallyConvex Ψ)
    hkBest = convexityRateSup (StronglyGeodesicallyConvex Φ) ∧
      hkBest = convexityRateSup (fun k ↦ LMSCondition (Module.finrank ℝ V) k F) ∧
      shkBest = convexityRateSup (StronglyGeodesicallyConvex Ψ) ∧
      shkBest = (if slopeInf F = ⊤ then ⊥ else hkBest - ((2 * (slopeInf F).toReal : ℝ) : EReal)) ∧
      ((¬∃ k, LMSCondition (Module.finrank ℝ V) k F) → shkBest = ⊥) := by
  let _ := hΩ.completeSpace_coe
  let _ := sigmaFinite_subdomainReference hΩ.measurableSet m
  let : GeodesicSpace (HKMeasure Ω) := hk_geodesicSpace_closed_convex hΩ hc
  intro Φ Ψ hkBest shkBest
  have necessary {k : ℝ} (hw : WeaklyGeodesicallyConvex Φ k) :
      LMSCondition (Module.finrank ℝ V) k F :=
    (hkchar_nec m hΩ hi hd hF.convexOn hF.map_zero Φ
      (relaxedEnergy_agreesOnInteriorDensities m hΩ hF hdom (Ioi 0)) k hw).1
  have sufficient {k : ℝ} (h : LMSCondition (Module.finrank ℝ V) k F) :
      StronglyGeodesicallyConvex Φ k :=
    lmsSufficiency_relaxedEnergy_subdomain m hΩ hF hdom k hF hd h
  have fixedRate (k : ℝ) := shkchar_tfae_relaxedEnergy m hΩ hc hi hd hF hdom k
  have shifted (k : ℝ) : WeaklyGeodesicallyConvex Ψ k ↔
      slopeInf F < ⊤ ∧ WeaklyGeodesicallyConvex Φ (k + 2 * (slopeInf F).toReal) :=
    (fixedRate k).out 1 3
  refine ⟨convexityRateSup_congr (fun k ↦ ⟨fun hw ↦ sufficient (necessary hw),
    prelim_rem_convexity_i_strong_weak⟩),
    convexityRateSup_congr (fun k ↦
      ⟨necessary, fun h ↦ prelim_rem_convexity_i_strong_weak (sufficient h)⟩),
    convexityRateSup_congr (fun k ↦ (fixedRate k).out 1 2), ?_, ?_⟩
  · split_ifs with hInf
    · apply convexityRateSup_of_empty
      rintro ⟨k, hk⟩
      exact ((shifted k).mp hk).1.ne hInf
    · exact convexityRateSup_translate _ fun k ↦
        (shifted k).trans (and_iff_right (lt_top_iff_ne_top.mpr hInf))
  · intro hnone
    apply convexityRateSup_of_empty
    rintro ⟨k, hk⟩
    exact hnone ⟨_, necessary ((shifted k).mp hk).2⟩

/-- Remark 4.18(a) and its spherical consequence from antigravity’s A1 theorem. The right neighbourhood is uniform
over all closed Euclidean domains with nonempty interior and their Haar reference.
Weak geodesic convexity at −2q fails on both HK and SHK. -/
theorem ex_rem_counter_measure {d : ℕ} (hd : 3 ≤ d) :
    let a := ((d : ℝ) - 1) / d
    ∃ ε > 0, ∀ q : Ioo (0 : ℝ) 1, (q : ℝ) ∈ Ico a (a + ε) →
      ∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
        [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
        (m : Measure V) [m.IsAddHaarMeasure] {Ω : Set V} (hΩ : IsClosed Ω),
        (interior Ω).Nonempty → Module.finrank ℝ V = d →
        letI := hΩ.completeSpace_coe
        letI := sigmaFinite_subdomainReference hΩ.measurableSet m
        let hE := isEnergyDensity_shifted q.property.1.le q.property.2.le
        let hz := (slopeZero_shifted q.property.1.le q.property.2.le).trans_ne (EReal.coe_ne_bot _)
        let Φ := fun μ : HKMeasure Ω ↦ relaxedEnergy (shifted q) hE (m.comap Subtype.val) μ
          (rayEnergy_negative_ne_top _ hE (.inr hz) μ)
        ¬ WeaklyGeodesicallyConvex Φ (-2 * q) ∧
          ¬ WeaklyGeodesicallyConvex (fun ν : SHKMeasure Ω ↦ Φ ν.toHKMeasure) (-2 * q) := by
  intro a
  obtain ⟨ε, hε, hfail⟩ := ex_counter_all hd
  refine ⟨ε, hε, ?_⟩
  intro q hq V _ _ _ _ _ m _ Ω hΩ hi hdim
  let _ := hΩ.completeSpace_coe
  let _ := sigmaFinite_subdomainReference hΩ.measurableSet m
  intro hE hz Φ
  have hd₁ : 1 ≤ Module.finrank ℝ V := by omega
  have hbad : ¬ LMSCondition (Module.finrank ℝ V) (-2 * q) (shifted q) := hdim ▸ hfail q hq
  constructor
  · intro hw
    exact hbad (hkchar_nec m hΩ hi hd₁ hE.convexOn hE.map_zero Φ
      (relaxedEnergy_agreesOnInteriorDensities m hΩ hE (.inr hz) (Ioi 0)) _ hw).1
  · intro hw
    have hLMS := (shkchar_nec_relaxedEnergy m hΩ hi hd₁ hE (.inr hz) _ hw).2.1
    have hinf := slopeInf_shifted q.property.1.le q.property.2
    apply hbad
    simpa only [hinf, EReal.toReal_coe, mul_zero, add_zero] using hLMS

/-- Table 1 (codex). At a fixed dimension, finite nonnegative combinations of globally
admissible rows have the weighted sum of their HK rates and of their shifted SHK rates. -/
theorem ex_table_finset_relaxedEnergy {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (m : Measure V) [m.IsAddHaarMeasure]
    {Ω : Set V} (hΩ : IsClosed Ω) (hd : 0 < Module.finrank ℝ V) {ι : Type*} (s : Finset ι)
    {α Λ L : ι → ℝ} {E : ι → ℝ → ℝ} (hα : ∀ i ∈ s, 0 ≤ α i)
    (hE : ∀ i ∈ s, IsEnergyDensity (E i))
    (hLMS : ∀ i ∈ s, LMSCondition (Module.finrank ℝ V) (Λ i) (E i))
    (hL : ∀ i ∈ s, slopeInf (E i) ≤ (L i : EReal))
    (hdom : IsFiniteMeasure (m.comap (Subtype.val : Ω → V)) ∨ slopeZero (fun c ↦ ∑ i ∈ s, α i * E i c) ≠ ⊥) :
    letI := hΩ.completeSpace_coe
    letI := sigmaFinite_subdomainReference hΩ.measurableSet m
    let F := fun c ↦ ∑ i ∈ s, α i * E i c
    let hF := isEnergyDensity_finset_weighted s hα hE
    let Φ := fun μ : HKMeasure Ω ↦ relaxedEnergy F hF (m.comap Subtype.val) μ
      (rayEnergy_negative_ne_top _ hF hdom μ)
    StronglyGeodesicallyConvex Φ (∑ i ∈ s, α i * Λ i) ∧
      StronglyGeodesicallyConvex (fun ν : SHKMeasure Ω ↦ Φ ν.toHKMeasure) (∑ i ∈ s, α i * (Λ i - 2 * L i)) := by
  let _ := hΩ.completeSpace_coe
  let _ := sigmaFinite_subdomainReference hΩ.measurableSet m
  intro F hF Φ
  obtain ⟨hHK, hSHK⟩ := tr_consequences_relaxedEnergy m hΩ hd hF hdom (lmsCondition_finset_weighted s hα hLMS)
  refine ⟨hHK, ?_⟩
  have rate : (∑ i ∈ s, α i * Λ i) - 2 * (∑ i ∈ s, α i * L i) = ∑ i ∈ s, α i * (Λ i - 2 * L i) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [← rate]
  exact hSHK _ (slopeInf_finset_weighted_le s hα hL)

section DimensionTwo

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] (m : Measure V) [m.IsAddHaarMeasure] {Ω : Set V}

open Filter in
open scoped Topology in
/-- Remark 4.4(b). The profile limit identifies the initial density slope.
The resulting SHK rate is sharp on the compact convex bodies of Corollary `tr:consequences`(iii). -/
theorem ex_rem_d2_sharp_relaxedEnergy (hΩ : IsClosed Ω) (hd : Module.finrank ℝ V = 2)
    {F F₁ F₂ : ℝ → ℝ} (hF : IsEnergyDensity F) (h₁ : ∀ c, 0 < c → HasDerivAt F (F₁ c) c)
    (h₂ : ∀ c, 0 < c → HasDerivAt F₁ (F₂ c) c) (hc : ConvexOn ℝ (Ioi 0) (Gof2 F))
    {K : NNReal} (hLip : LipschitzOnWith K (Gof2 F) (Ioi 0))
    (hG : Tendsto (Gof2 F) (𝓝[>] 0) (𝓝 0)) :
    letI := hΩ.completeSpace_coe
    letI := sigmaFinite_subdomainReference hΩ.measurableSet m
    ∃ hz : slopeZero F ≠ ⊥,
      let φ := fun μ : HKMeasure Ω ↦ relaxedEnergy F hF (m.comap Subtype.val) μ
        (rayEnergy_negative_ne_top _ hF (.inr hz) μ)
      let k := 2 * ((slopeZero F).toReal - (slopeInf F).toReal)
      StronglyGeodesicallyConvex φ (2 * (slopeZero F).toReal) ∧
        StronglyGeodesicallyConvex (fun ν : SHKMeasure Ω ↦ φ ν.toHKMeasure) k ∧
        (IsCompact Ω → Convex ℝ Ω → (interior Ω).Nonempty → Real.pi / 2 < Metric.diam Ω →
          IsGreatest {l | WeaklyGeodesicallyConvex (fun ν : SHKMeasure Ω ↦ φ ν.toHKMeasure) l} k) := by
  let _ := hΩ.completeSpace_coe
  let _ := sigmaFinite_subdomainReference hΩ.measurableSet m
  have hend := ex_d2_lipschitz_endpoints hF h₁ hc hLip
  have hzero := ex_rem_d2_slopeZero_of_profile_limit hF h₁ hG (EReal.tendsto_coe.mpr hend.1)
  have hz := hzero.trans_ne (EReal.coe_ne_bot _)
  refine ⟨hz, ?_⟩
  intro φ k
  obtain ⟨hhk, hshk⟩ := ex_d2_relaxedEnergy m hΩ hd hF (.inr hz) h₁ h₂ hc hLip
  have hzreal := congrArg EReal.toReal hzero
  have hinf := congrArg EReal.toReal hend.2.2
  simp only [EReal.toReal_coe] at hzreal hinf
  have hstrong : StronglyGeodesicallyConvex (fun ν : SHKMeasure Ω ↦ φ ν.toHKMeasure) k := by
    simpa only [k, hzreal, hinf] using hshk
  refine ⟨by simpa only [hzreal] using hhk, hstrong, ?_⟩
  intro _ hconv hi _
  let : GeodesicSpace (SHKMeasure Ω) := shk_geodesicSpace_closed_convex hΩ hconv
  refine ⟨prelim_rem_convexity_i_strong_weak hstrong, ?_⟩
  intro l hw
  have hbound := (shkchar_nec_relaxedEnergy m hΩ hi (by omega) hF (.inr hz) l hw).2.2 _ hzero.symm
  simpa only [k, hzreal] using hbound

/-- Example 4.5(a). The negative square-root energy has HK rate zero in dimension
two with finite reference volume. -/
theorem ex_d2_neg_sqrt_hk (hΩ : IsClosed Ω) (hd : Module.finrank ℝ V = 2)
    (hfin : IsFiniteMeasure (m.comap (Subtype.val : Ω → V))) :
    letI := hΩ.completeSpace_coe
    letI := sigmaFinite_subdomainReference hΩ.measurableSet m
    let φ := fun μ : HKMeasure Ω ↦ relaxedEnergy (fun c ↦ -Real.sqrt c) ex_d2_neg_sqrt_density
      (m.comap Subtype.val) μ (rayEnergy_negative_ne_top _ ex_d2_neg_sqrt_density (.inl hfin) μ)
    StronglyGeodesicallyConvex φ 0 := by
  let _ := hΩ.completeSpace_coe
  let _ := sigmaFinite_subdomainReference hΩ.measurableSet m
  exact (tr_consequences_relaxedEnergy m hΩ (by omega) ex_d2_neg_sqrt_density
    (.inl hfin) (hd ▸ ex_d2_neg_sqrt_lms)).1

/-- Example 4.5(a). Every real power at least one has HK rate zero in dimension two. -/
theorem ex_d2_power_hk (hΩ : IsClosed Ω) (hd : Module.finrank ℝ V = 2) {p : ℝ} (hp : 1 ≤ p) :
    letI := hΩ.completeSpace_coe
    letI := sigmaFinite_subdomainReference hΩ.measurableSet m
    let hF := (ex_d2_power_density hp).1
    let φ := fun μ : HKMeasure Ω ↦ relaxedEnergy (fun c ↦ c ^ p) hF (m.comap Subtype.val) μ
      (rayEnergy_negative_ne_top _ hF (.inr (ex_d2_power_density hp).2) μ)
    StronglyGeodesicallyConvex φ 0 := by
  let _ := hΩ.completeSpace_coe
  let _ := sigmaFinite_subdomainReference hΩ.measurableSet m
  exact (tr_consequences_relaxedEnergy m hΩ (by omega) (ex_d2_power_density hp).1
    (.inr (ex_d2_power_density hp).2) (lmsCondition_positivePower (by omega) hp)).1

/-- Example 4.5(c). On a closed convex two-dimensional domain with interior, the weak HK
and SHK rates of the shifted energy obey the same complete scalar classification. -/
theorem ex_d2_shifted_measure_iff (hΩ : IsClosed Ω) (hc : Convex ℝ Ω)
    (hi : (interior Ω).Nonempty) (hd : Module.finrank ℝ V = 2)
    {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (l : ℝ) :
    letI := hΩ.completeSpace_coe
    letI := sigmaFinite_subdomainReference hΩ.measurableSet m
    let hF := isEnergyDensity_shifted hq.le hq1.le
    let hz := (slopeZero_shifted hq.le hq1.le).trans_ne (EReal.coe_ne_bot _)
    let φ := fun μ : HKMeasure Ω ↦ relaxedEnergy (shifted q) hF (m.comap Subtype.val) μ
      (rayEnergy_negative_ne_top _ hF (.inr hz) μ)
    (WeaklyGeodesicallyConvex φ l ↔ 1 / 2 ≤ q ∧ l ≤ -2 * q) ∧
      (WeaklyGeodesicallyConvex (fun ν : SHKMeasure Ω ↦ φ ν.toHKMeasure) l ↔
        1 / 2 ≤ q ∧ l ≤ -2 * q) := by
  let _ := hΩ.completeSpace_coe
  let _ := sigmaFinite_subdomainReference hΩ.measurableSet m
  let : GeodesicSpace (HKMeasure Ω) := hk_geodesicSpace_closed_convex hΩ hc
  let : GeodesicSpace (SHKMeasure Ω) := shk_geodesicSpace_closed_convex hΩ hc
  intro hF hz φ
  have hdim : 1 ≤ Module.finrank ℝ V := by omega
  have hiff : LMSCondition (Module.finrank ℝ V) l (shifted q) ↔ 1 / 2 ≤ q ∧ l ≤ -2 * q :=
    hd ▸ ex_d2_shifted_lms_iff hq hq1 l
  have hinf := slopeInf_shifted hq.le hq1
  have both (h : 1 / 2 ≤ q ∧ l ≤ -2 * q) := tr_consequences_relaxedEnergy m hΩ hdim hF
    (.inr hz) (hiff.mpr h)
  refine ⟨⟨fun hw ↦ hiff.mp ((hkchar_nec m hΩ hi hdim hF.convexOn hF.map_zero φ
    (relaxedEnergy_agreesOnInteriorDensities m hΩ hF (.inr hz) (Ioi 0)) l hw).1),
    fun h ↦ prelim_rem_convexity_i_strong_weak (both h).1⟩, ⟨?_, ?_⟩⟩
  · intro hw
    apply hiff.mp
    simpa only [hinf, EReal.toReal_coe, mul_zero, add_zero] using
      (shkchar_nec_relaxedEnergy m hΩ hi hdim hF (.inr hz) l hw).2.1
  · intro h
    apply prelim_rem_convexity_i_strong_weak
    simpa only [mul_zero, sub_zero] using (both h).2 0 hinf.le

end DimensionTwo

end EVIPaper.Sec4
