module

public import CurvatureSign.Normed.AffineDifferential
public import EVIPaper.Sec2.MS.DiniExtendedObservers
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# An affine energy admits a local EVI exactly on Euclidean normed planes

In the Euclidean case the minimizing velocity represents the covector.
The actual translation semigroup solves the EVI with equality at every
time and for every observer.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.Normed

open Set Filter MeasureTheory EVIPaper EVIPaper.Sec2
open scoped InnerProductSpace Topology

variable {V : Type*} [NormedAddCommGroup V]

private theorem inner_affineVelocity [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (l : V →L[ℝ] ℝ) (z : V) : ⟪affineVelocity l,z⟫_ℝ = l z := by
  let v := affineVelocity l
  let f := fun s : ℝ ↦ velocityObjective l (v+s • z)
  have hm : IsLocalMin f 0 := by
    apply Filter.Eventually.of_forall
    intro s
    simpa [f,v] using affineVelocity_minimal l (v+s • z)
  have line : HasDerivAt (fun s : ℝ ↦ v+s • z) z 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).smul_const z).const_add v)
  have dl := l.hasFDerivAt.comp_hasDerivAt 0 line
  have H := (line.norm_sq.div_const 2).sub dl
  have df : HasDerivAt f (⟪v,z⟫_ℝ-l z) 0 := by
    convert H using 1
    · ext s
      rfl
    · simp
  exact sub_eq_zero.mp (hm.hasDerivAt_eq_zero df)

variable [NormedSpace ℝ V] [FiniteDimensional ℝ V] [StrictConvexSpace ℝ V]

/-- Every translation orbit is globally Lipschitz in time with constant
the norm of its exact minimizing velocity. -/
theorem affine_translation_lipschitz (l : V →L[ℝ] ℝ) (x : V) :
    LipschitzWith ‖affineVelocity l‖₊ (fun t : ℝ ↦ x+t • affineVelocity l) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro s t
  rw [dist_add_left,dist_eq_norm, ← sub_smul,norm_smul,Real.dist_eq]
  simp [mul_comm]

/-- For an inner-product norm the exact affine translation realizes the EVI
at modulus zero with equality, globally and against every observer. -/
theorem affine_translation_evi_eq (h : InnerProductSpaceable V) (l : V →L[ℝ] ℝ)
    (x w : V) (t : ℝ) :
    upperRightDini (fun s ↦ halfNormSq (x+s • affineVelocity l-w)) t =
      ((l (x+t • affineVelocity l)-l w : ℝ) : EReal) := by
  let _ : InnerProductSpace ℝ V := InnerProductSpace.ofNorm ℝ h.parallelogram_identity
  let v := affineVelocity l
  have line : HasDerivAt (fun s : ℝ ↦ x+s • v-w) v t := by
    simpa using ((((hasDerivAt_id t).smul_const v).const_add x).sub_const w)
  apply upperRightDini_of_deriv
  convert line.norm_sq.div_const 2 using 1
  · rfl
  · rw [real_inner_comm v (x+t • v-w), inner_affineVelocity l, map_sub]
    ring

/-- The translation is also a solution in the library's differential EVI
formulation and has the prescribed initial value. -/
theorem affine_translation_isEVISolutionDini (h : InnerProductSpaceable V)
    (l : V →L[ℝ] ℝ) (x : V) :
    IsEVISolutionDini (affineEnergy l) 0 (fun t ↦ x+t • affineVelocity l) ∧
      StartsAt (fun t : ℝ ↦ x+t • affineVelocity l) x := by
  have hc := (affine_translation_lipschitz l x).continuous
  refine ⟨⟨fun _ _ ↦ EReal.coe_lt_top _,hc.continuousOn,?_⟩,?_⟩
  · intro w _ t _
    have E := affine_translation_evi_eq h l x w t
    have eqcost : (fun s : ℝ ↦ halfNormSq (x+s • affineVelocity l-w)) =
        fun s ↦ (1/2:ℝ)*dist (x+s • affineVelocity l) w^2 := by
      ext s
      rw [halfNormSq,dist_eq_norm]
      ring
    rw [eqcost,upperRightDini_const_mul (by norm_num : (0:ℝ) ≤ 1/2)] at E
    rw [E]
    simp only [zero_div, zero_mul, EReal.coe_zero, add_zero, affineEnergy,
      EReal.toReal_coe, EReal.coe_le_coe_iff]
    linarith
  · simpa [StartsAt] using (hc.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))

/-- The nontrivial local-interval assertion in Proposition p:normed. An
arbitrary trajectory and an arbitrary modulus may be used for necessity.
For sufficiency an exact translation works from any initial point. -/
theorem affine_local_evi_iff_euclidean (hdim : Module.finrank ℝ V = 2)
    (l : V →L[ℝ] ℝ) (hl : l ≠ 0)
    (smooth : ∀ y : V, y ≠ 0 → DifferentiableAt ℝ (fun z : V ↦ ‖z‖) y) :
    (∃ (a b lam : ℝ) (u : ℝ → V), a < b ∧ AbsolutelyContinuousOnInterval u a b ∧
      ∀ t ∈ Ioo a b, AffineEVIAt l lam u t) ↔ InnerProductSpaceable V := by
  constructor
  · rintro ⟨a,b,lam,u,hab,hu,hevi⟩
    exact plane_innerProductSpaceable_of_local_evi hdim l hl smooth hab u hu hevi
  · intro h
    let x := (0:V)
    refine ⟨0,1,0,fun t ↦ x+t • affineVelocity l,zero_lt_one,
      (affine_translation_lipschitz l x).lipschitzOnWith.absolutelyContinuousOnInterval,?_⟩
    intro t _ w
    simp [affine_translation_evi_eq h l x w t]

end CurvatureSign.Normed

