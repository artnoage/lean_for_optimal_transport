module

public import CurvatureSign.Transport.MeanPotential
public import CurvatureSign.Transport.QuadraticParticleAlignment
public import CurvatureSign.GraphCones.EquilateralRealization

/-!
# Displacement convexity of a Lipschitz mean on every ordinary geodesic

A point realizing the correct fractions of the endpoint distance lies on a
particle geodesic. The convex bound at that point can be integrated without
making a measurable selection of geodesics.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.Transport

open Set Real MeasureTheory GradientFlows EVIPaper EVIPaper.Sec2
open scoped NNReal

variable {Y : Type*} [MetricSpace Y]

private theorem potential_at_fraction (g : GeodesicSpace Y) {V : Y → ℝ}
    (conv : ∀ γ, IsGeodesic γ → ConvexOn ℝ (Icc 0 1) (fun u ↦ V (γ u)))
    {x z y : Y} {t : ℝ} (ht : t ∈ Icc 0 1) (left : dist z x = t*dist x y)
    (right : dist z y = (1-t)*dist x y) : V z ≤ (1-t)*V x+t*V y := by
  by_cases same : x = y
  · subst y
    have e : z = x := dist_eq_zero.mp (by simpa using left)
    rw [e]
    linarith
  have l : dist x z = t*dist x y := (dist_comm _ _).trans left
  obtain ⟨γ,hγ,passes⟩ := GraphCone.exists_geodesic_through_of_dist_add g
    (p := x) (q := z) (r := y) (by rw [l,right]; ring)
  rw [l,mul_div_cancel_right₀ _ (dist_pos.mpr same).ne'] at passes
  have B := (conv γ hγ.1).2 (x := 0) zero_mem_unit (y := 1) one_mem_unit
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  simpa only [smul_eq_mul,mul_zero,mul_one,zero_add,hγ.2.1,hγ.2.2,passes] using B

variable [MeasurableSpace Y] [BorelSpace Y] [TopologicalSpace.SeparableSpace Y] [CompleteSpace Y]

/-- Convexity at any Wasserstein point dividing an endpoint distance into the
specified proportions. This applies to every intermediate law on a chord. -/
theorem meanPotential_at_fraction (g : GeodesicSpace Y) {K : ℝ≥0} {V : Y → ℝ}
    (hV : LipschitzWith K V)
    (conv : ∀ γ, IsGeodesic γ → ConvexOn ℝ (Icc 0 1) (fun u ↦ V (γ u)))
    {μ η ν : Wasserstein Y 2} {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (left : dist η μ = t*dist μ ν) (right : dist η ν = (1-t)*dist μ ν) :
    meanPotential V η ≤ (1-t)*meanPotential V μ+t*meanPotential V ν := by
  obtain ⟨P⟩ := exists_commonBasePlan η μ ν
  obtain ⟨I,H⟩ := mapped_meanPotential hV P.law measurable_fst P.map_anchor
  obtain ⟨Ix,Hx⟩ := mapped_meanPotential hV P.law (measurable_fst.comp measurable_snd) P.map_left
  obtain ⟨Iy,Hy⟩ := mapped_meanPotential hV P.law (measurable_snd.comp measurable_snd) P.map_right
  have B : (fun p ↦ V p.1) ≤ᵐ[P.law.toMeasure] fun p ↦ (1-t)*V p.2.1+t*V p.2.2 := by
    filter_upwards [P.ae_particle_fractions ht ht' left right] with p hp
    exact potential_at_fraction g conv ⟨ht.le,ht'.le⟩ hp.1 hp.2
  have integral := integral_mono_ae I ((Ix.const_mul (1-t)).add (Iy.const_mul t)) B
  simp only [Pi.add_apply] at integral
  rwa [integral_add (Ix.const_mul _) (Iy.const_mul _),integral_const_mul,integral_const_mul,H,Hx,Hy] at integral

/-- On a complete separable geodesic base, a Lipschitz potential convex along
all base geodesics has a mean convex along every quadratic Wasserstein geodesic. -/
theorem meanPotential_convex_on_chord (g : GeodesicSpace Y) {K : ℝ≥0} {V : Y → ℝ}
    (hV : LipschitzWith K V)
    (conv : ∀ γ, IsGeodesic γ → ConvexOn ℝ (Icc 0 1) (fun u ↦ V (γ u)))
    {γ : ℝ → Wasserstein Y 2} (hγ : IsGeodesic γ) :
    ConvexOn ℝ (Icc 0 1) (fun t ↦ meanPotential V (γ t)) := by
  refine ⟨convex_Icc 0 1,?_⟩
  intro s hs u hu a b ha hb hab
  simp only [smul_eq_mul]
  rcases ha.eq_or_lt with h | ha'
  · subst a
    simp [show b = 1 by linarith only [hab]]
  rcases hb.eq_or_lt with h | hb'
  · subst b
    simp [show a = 1 by linarith only [hab]]
  let v := a*s+b*u
  have hv : v ∈ Icc 0 1 := (convex_Icc (0:ℝ) 1) hs hu ha hb hab
  have ha₁ : a = 1-b := by linarith only [hab]
  have sub₁ : s-v = b*(s-u) := by dsimp [v]; rw [ha₁]; ring
  have sub₂ : u-v = (1-b)*(u-s) := by dsimp [v]; rw [ha₁]; ring
  have left : dist (γ v) (γ s) = b*dist (γ s) (γ u) := by
    rw [hγ.dist_eq v hv s hs,hγ.dist_eq s hs u hu,sub₁,abs_mul,abs_of_nonneg hb,abs_sub_comm s u]
    ring
  have right : dist (γ v) (γ u) = (1-b)*dist (γ s) (γ u) := by
    rw [hγ.dist_eq v hv u hu,hγ.dist_eq s hs u hu,sub₂,abs_mul,abs_of_nonneg (ha₁ ▸ ha)]
    ring
  have bound := meanPotential_at_fraction g hV conv hb' (by linarith only [ha',hab]) left right
  simpa only [← ha₁] using bound

end CurvatureSign.Transport
