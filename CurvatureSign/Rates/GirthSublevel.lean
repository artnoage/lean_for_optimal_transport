module

public import CurvatureSign.Rates.GirthConfinement
public import CurvatureSign.GraphCones.ArclengthSplit

/-!
# Sublevels of the radially shifted energy

On a physical cone the shift by ℓ times half the squared radius increases
the endpoint convexity modulus by exactly ℓ on each supplied geodesic.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.GraphCone

open Set Real EVIPaper EVIPaper.Sec2 EVIPaper.Sec5 EVIPaper.PhysicalCone

variable {Γ : Type*} [MetricSpace Γ] {φ : PhysicalCone Γ → EReal} {lam ell c : ℝ}

noncomputable def radialShift (φ : PhysicalCone Γ → EReal) (ell : ℝ) (p : PhysicalCone Γ) :
    EReal := φ p + ((ell / 2 * radius p ^ 2 : ℝ) : EReal)

omit [MetricSpace Γ] in
theorem radialShift_dom (φ : PhysicalCone Γ → EReal) (ell : ℝ) :
    dom (radialShift φ ell) = dom φ := by
  ext p
  simp only [mem_dom, radialShift, add_coe_lt_top_iff]

omit [MetricSpace Γ] in
private theorem radialShift_eq_coe (hbot : NeverBot φ) {p : PhysicalCone Γ} (hp : p ∈ dom φ) :
    radialShift φ ell p = (((φ p).toReal + ell / 2 * radius p ^ 2 : ℝ) : EReal) := by
  rw [radialShift, EReal.coe_add, coe_toReal_of_mem_dom hbot hp]

theorem radialShift_lsc (hφ : LowerSemicontinuous φ) : LowerSemicontinuous (radialShift φ ell) := by
  have hr : Continuous (fun p : PhysicalCone Γ ↦ ell / 2 * radius p ^ 2) :=
    continuous_const.mul (continuous_radius.pow 2)
  exact hφ.add' (continuous_coe_real_ereal.comp hr).lowerSemicontinuous fun _ ↦
    EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))

theorem radialShift_endpoint (hbot : NeverBot φ) {γ : ℝ → PhysicalCone Γ}
    (hγ : IsGeodesic γ) (hadm : EndpointInequality φ lam γ) :
    EndpointInequality (radialShift φ ell) (lam + ell) γ := by
  intro h₀ h₁ t ht
  rw [radialShift_dom] at h₀ h₁
  have h := add_le_add_left (hadm h₀ h₁ t ht) (((ell / 2 * radius (γ t) ^ 2 : ℝ) : EReal))
  rw [← EReal.coe_add] at h
  rw [radialShift_eq_coe hbot h₀, radialShift_eq_coe hbot h₁, EReal.toReal_coe, EReal.toReal_coe]
  apply h.trans_eq
  congr 1
  rw [radius_sq_on_segment hγ ht]
  ring

theorem radialShift_msConvex (hbot : NeverBot φ) (hφ : MSConvex φ lam) :
    MSConvex (radialShift φ ell) (lam + ell) := by
  intro x hx y hy
  rw [radialShift_dom] at hx hy
  obtain ⟨γ, hγ, hadm⟩ := hφ x hx y hy
  exact ⟨γ, hγ, radialShift_endpoint hbot hγ.1 hadm⟩

/-- Every supplied admissible chord stays in the finite shifted sublevel of
its endpoints when the shifted modulus is nonnegative. -/
theorem radialShift_chord_sublevel (hbot : NeverBot φ) (hmod : 0 ≤ lam + ell)
    {x y : PhysicalCone Γ} {γ : ℝ → PhysicalCone Γ} (hγ : IsGeodesicBetween γ x y)
    (hadm : EndpointInequality φ lam γ)
    (hx : radialShift φ ell x ≤ (c : EReal)) (hy : radialShift φ ell y ≤ (c : EReal))
    {t : ℝ} (ht : t ∈ Icc 0 1) : radialShift φ ell (γ t) ≤ (c : EReal) := by
  have hx' : x ∈ dom (radialShift φ ell) := hx.trans_lt (EReal.coe_lt_top c)
  have hy' : y ∈ dom (radialShift φ ell) := hy.trans_lt (EReal.coe_lt_top c)
  have h := (MetricFlows.endpointInequality_mono (radialShift_endpoint hbot hγ.1 hadm) hmod)
    (hγ.2.1 ▸ hx') (hγ.2.2 ▸ hy') t ht
  rw [radialShift_dom] at hx' hy'
  rw [hγ.2.1, hγ.2.2, radialShift_eq_coe hbot hx', radialShift_eq_coe hbot hy',
    EReal.toReal_coe, EReal.toReal_coe] at h
  rw [radialShift_eq_coe hbot hx', EReal.coe_le_coe_iff] at hx
  rw [radialShift_eq_coe hbot hy', EReal.coe_le_coe_iff] at hy
  apply h.trans (EReal.coe_le_coe_iff.mpr ?_)
  linarith only [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left hy ht.1]

theorem radialShift_sublevel_hasChords (hbot : NeverBot φ) (hφ : MSConvex φ lam)
    (hmod : 0 ≤ lam + ell) : HasChordsIn {p | radialShift φ ell p ≤ (c : EReal)} := by
  intro x hx y hy
  have hfin {p : PhysicalCone Γ} (hp : radialShift φ ell p ≤ (c : EReal)) : p ∈ dom φ := by
    rw [← radialShift_dom φ ell]
    exact hp.trans_lt (EReal.coe_lt_top c)
  obtain ⟨γ, hγ, hadm⟩ := hφ x (hfin hx) y (hfin hy)
  exact ⟨γ, hγ, fun _ ht ↦ radialShift_chord_sublevel hbot hmod hγ hadm hx hy ht⟩

/-- For the original finite arclength graph, a finite shifted sublevel is
either incident to the apex or supported in a single open hemisphere. -/
theorem ArclengthGraph.radialShift_sublevel_alternative (G : ArclengthGraph Γ)
    (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ) (hφ : MSConvex φ lam)
    (hmod : 0 ≤ lam + ell) (hne : ∃ p, radialShift φ ell p ≤ (c : EReal)) :
    φ apex ≤ (c : EReal) ∨ ∃ q : Γ × Ioi (0 : ℝ),
      radialShift φ ell (positive q) ≤ (c : EReal) ∧ ∀ y, radialShift φ ell y ≤ (c : EReal) →
        (q.2 : ℝ) ≤ radialCoord q.1 y ∧ dist q.1 (baseWithDefault q.1 y) < π / 2 := by
  by_cases ho : φ apex ≤ (c : EReal)
  · exact Or.inl ho
  right
  obtain ⟨H, _, _⟩ := G.exists_short_presentation pi_pos
  apply H.supporting_hemisphere ((radialShift_lsc hlsc).isClosed_preimage (c : EReal))
    hne (radialShift_sublevel_hasChords hbot hφ hmod)
  simpa [radialShift] using ho

end CurvatureSign.GraphCone
