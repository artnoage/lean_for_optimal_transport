module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxGeodesicAdmissibility
public import EVIPaper.Found.E.HopfLaxMeasureProfiles
public import EVIPaper.Found.E.HopfLaxGeodesicValues
public import EVIPaper.Found.E.Separation

/-! codex. LMS23, Theorem 5.1. Along every given constant-speed HK geodesic,
the two Hopf–Lax potentials attain the scaled dual bound on every subinterval.
At every time the support of the measure lies in their contact set. -/

@[expose] public section

namespace EVIPaper.LogEntropyTransport

open MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] [SecondCountableTopology E]
  {γ : ℝ → HKMeasure E} {f g : E → EReal}

/-- The real integral of an extended potential. For the profiles below its finite-value
set has full measure and its real representative is integrable, including at the endpoints. -/
noncomputable def profileIntegral (μ : HKMeasure E) (w : E → EReal) : ℝ :=
  ∫ x, (w x).toReal ∂μ.toFiniteMeasure.toMeasure

omit [NormedSpace ℝ E] in
private theorem geodesic_profile_increment (hγ : Sec2.IsGeodesic γ) (w : ℝ → E → EReal)
    (hdata : ∀ t ∈ Icc (0 : ℝ) 1, ProfileIntegralData (γ t).toFiniteMeasure.toMeasure (w t))
    (hfloor : ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ 1 → ∀ x,
      ((-1 / (2 * (t - s)) : ℝ) : EReal) ≤ w s x)
    (hstep : ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ 1 → w t ≤ forwardHopfLax (t - s) (w s))
    (hends : profileIntegral (γ 1) (w 1) - profileIntegral (γ 0) (w 0) =
      hkDistance (γ 0) (γ 1) ^ 2 / 2)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) :
    profileIntegral (γ t) (w t) - profileIntegral (γ s) (w s) =
      hkDistance (γ s) (γ t) ^ 2 / (2 * (t - s)) := by
  apply hγ.dual_increment_eq (fun a ↦ profileIntegral (γ a) (w a)) _ hends hs hst ht
  intro a b ha hab hb
  have h₀ := hdata a ⟨ha, hab.le.trans hb⟩
  have h₁ := hdata b ⟨ha.trans hab.le, hb⟩
  exact hk_weak_duality_of_le_forwardHopfLax (γ a) (γ b) (sub_pos.mpr hab)
    h₀.measurable h₁.measurable (h₀.finite_ae.mono fun _ hx ↦ hx.1)
    (h₁.finite_ae.mono fun _ hx ↦ hx.2) h₀.integrable h₁.integrable
    (hfloor a b ha hab hb) (hstep a b ha hab hb)

/-- LMS23 (5.1). The forward and backward dual objectives both equal the scaled
squared HK distance, including for subintervals that meet either endpoint. -/
theorem IsTightOptimalDualPair.geodesic_dual_attainment
    (h : IsTightOptimalDualPair (γ 0).toFiniteMeasure (γ 1).toFiniteMeasure 1 f g)
    (hγ : Sec2.IsGeodesic γ) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) :
    let u := fun x ↦ dualSourcePotential 1 (f x)
    let v := fun y ↦ dualTargetPotential 1 (g y)
    (profileIntegral (γ t) (forwardHopfLax t u) - profileIntegral (γ s) (forwardHopfLax s u) =
      hkDistance (γ s) (γ t) ^ 2 / (2 * (t - s))) ∧
    (profileIntegral (γ t) (backwardHopfLax (1-t) v) -
      profileIntegral (γ s) (backwardHopfLax (1-s) v) =
      hkDistance (γ s) (γ t) ^ 2 / (2 * (t - s))) := by
  let u := fun x ↦ dualSourcePotential 1 (f x)
  let v := fun y ↦ dualTargetPotential 1 (g y)
  have hu (x : E) := half_floor_le_dualSourcePotential_one (f x)
  have hv (y : E) := dualTargetPotential_one_le_half_cap (g y)
  obtain ⟨hfwd, hback⟩ := (log_tight_iff_hopfLax_tight f g).mp ⟨h.target_tight, h.source_tight⟩
  have hdata (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) := h.profile_data_at ha.1 ha.2
    (γ a).toFiniteMeasure (fun he ↦ by rw [he]) (fun he ↦ by rw [he])
  have hends : profileIntegral (γ 1) v - profileIntegral (γ 0) u =
      hkDistance (γ 0) (γ 1) ^ 2 / 2 := h.toIsBorelOptimalDualPair.endpoint_integral_eq
  constructor
  · apply geodesic_profile_increment hγ (fun a ↦ forwardHopfLax a u)
      (fun a ha ↦ (hdata a ha).1) (fun _ _ ha hab hb ↦ forwardHopfLax_timeStep_floor ha hab hb hu)
      (fun _ _ ha hab hb ↦ forwardHopfLax_timeStep_order ha hab hb hu) _ hs hst ht
    rwa [show forwardHopfLax 0 u = u from funext (forwardHopfLax_zero u),
      show forwardHopfLax 1 u = v from hfwd.symm]
  · apply geodesic_profile_increment hγ (fun a ↦ backwardHopfLax (1-a) v)
      (fun a ha ↦ (hdata a ha).2) (fun _ _ _ hab hb ↦ backwardHopfLax_timeStep_floor hab hb v)
      (fun _ _ ha hab hb ↦ backwardHopfLax_timeStep_order ha hab hb hv) _ hs hst ht
    rwa [sub_self, sub_zero, show backwardHopfLax 0 v = v from funext (backwardHopfLax_zero v),
      show backwardHopfLax 1 v = u from hback.symm]

/-- LMS23 Theorem 5.1(2). The inclusion holds for every given geodesic, even if several
geodesics connect its endpoints. Tightness gives the whole base as contact set at times 0 and 1. -/
theorem IsTightOptimalDualPair.support_subset_hopfLaxContactSet
    (h : IsTightOptimalDualPair (γ 0).toFiniteMeasure (γ 1).toFiniteMeasure 1 f g)
    (hγ : Sec2.IsGeodesic γ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (γ t).toFiniteMeasure.toMeasure.support ⊆
      hopfLaxContactSet t (fun x ↦ dualSourcePotential 1 (f x))
        (fun y ↦ dualTargetPotential 1 (g y)) := by
  let u := fun x ↦ dualSourcePotential 1 (f x)
  let v := fun y ↦ dualTargetPotential 1 (g y)
  change _ ⊆ hopfLaxContactSet t u v
  obtain ⟨hfwd, hback⟩ := (log_tight_iff_hopfLax_tight f g).mp ⟨h.target_tight, h.source_tight⟩
  rcases ht.1.eq_or_lt with he | hpos
  · subst t
    rw [hopfLaxContactSet_zero_of_tight hback]
    exact subset_univ _
  rcases ht.2.lt_or_eq with hlt | he
  · obtain ⟨hF, hB⟩ := h.profile_data_at ht.1 ht.2 (γ t).toFiniteMeasure
      (fun he ↦ by rw [he]) (fun he ↦ by rw [he])
    apply support_subset_hopfLaxContactSet_of_integral_eq _ hpos hlt
      (fun x ↦ half_floor_le_dualSourcePotential_one (f x))
      (fun y ↦ dualTargetPotential_one_le_half_cap (g y)) hfwd.le hF.integrable hB.integrable
    obtain ⟨h₁, h₂⟩ := h.geodesic_dual_attainment hγ (s := 0) le_rfl hpos ht.2
    have hsame := h₁.trans h₂.symm
    change profileIntegral (γ t) (forwardHopfLax t u) - profileIntegral (γ 0) (forwardHopfLax 0 u) =
      profileIntegral (γ t) (backwardHopfLax (1-t) v) - profileIntegral (γ 0) (backwardHopfLax (1-0) v) at hsame
    rw [sub_zero, show backwardHopfLax 1 v = u from hback.symm,
      show forwardHopfLax 0 u = u from funext (forwardHopfLax_zero u)] at hsame
    exact sub_left_injective hsame
  · subst t
    rw [hopfLaxContactSet_one_of_tight hfwd]
    exact subset_univ _

end EVIPaper.LogEntropyTransport
