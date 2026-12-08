module

public import CurvatureSign.Transport.HyperbolicMotions
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Collision parameters in the hyperbolic plane

The parameters which bring two geodesics together at the same time
form a planar null set. The complement for countably many target paths
meets every neighbourhood of the identity motion.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.Transport

open Set Filter MeasureTheory EVIPaper.Sec2
open scoped UpperHalfPlane Topology NNReal ENNReal

/-- Trace of the possible collision parameters for two parameterized paths. -/
noncomputable def collisionTrace (c d : ℝ → ℍ) : Set (ℝ × ℝ) :=
  (fun t ↦ collisionParameter ((c t : ℂ),(d t : ℂ))) '' Icc 0 1

/-- A synchronized collision trace has Hausdorff dimension at most one. -/
theorem collisionTrace_dimH {c d : ℝ → ℍ} (hc : IsGeodesic c) (hd : IsGeodesic d) :
    dimH (collisionTrace c d) ≤ 1 := by
  obtain ⟨L,hL⟩ := hyperbolic_geodesic_lipschitz_coe hc
  obtain ⟨M,hM⟩ := hyperbolic_geodesic_lipschitz_coe hd
  let f := fun t : ℝ ↦ ((c t : ℂ),(d t : ℂ))
  have hf : LipschitzOnWith (max L M) f (Icc 0 1) := hL.prodMk hM
  apply le_trans _ ((dimH_mono (subset_univ (Icc (0:ℝ) 1))).trans_eq Real.dimH_univ)
  apply dimH_image_le_of_locally_lipschitzOn
  intro t ht
  have smooth : ContDiffAt ℝ 1 collisionParameter (f t) := by
    have him : (f t).1.im ≠ 0 := (c t).im_ne_zero
    change ContDiffAt ℝ 1 (fun p : ℂ × ℂ ↦ (Complex.imCLM p.2 / Complex.imCLM p.1,
      Complex.reCLM p.2 - (Complex.imCLM p.2 / Complex.imCLM p.1) * Complex.reCLM p.1)) (f t)
    fun_prop (disch := exact him)
  obtain ⟨K,U,hU,hK⟩ := smooth.exists_lipschitzOnWith
  refine ⟨K*max L M,Icc 0 1 ∩ f ⁻¹' U,inter_mem self_mem_nhdsWithin ((hf.continuousOn t ht) hU),?_⟩
  exact hK.comp (hf.mono inter_subset_left) (fun _ hx ↦ hx.2)

private theorem plane_dim : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp [Module.finrank_prod]

/-- The synchronized collision trace has zero planar Lebesgue measure. -/
theorem volume_collisionTrace {c d : ℝ → ℍ} (hc : IsGeodesic c) (hd : IsGeodesic d) :
    volume (collisionTrace c d) = 0 := by
  apply measure_zero_of_dimH_lt (d := (Module.finrank ℝ (ℝ × ℝ) : ℝ≥0))
  · push_cast
    exact Measure.absolutelyContinuous_isAddHaarMeasure _ _
  · rw [plane_dim]
    exact (collisionTrace_dimH hc hd).trans_lt (by norm_num)

/-- A positive dilation and horizontal translation arbitrarily close to
identity can avoid simultaneous collisions with any countable family
of given geodesics. -/
theorem exists_motion_avoiding {κ : Type*} [Countable κ] {c : ℝ → ℍ} (hc : IsGeodesic c)
    {d : κ → ℝ → ℍ} (hd : ∀ i, IsGeodesic (d i))
    {U : Set (ℝ × ℝ)} (hU : U ∈ 𝓝 ((1:ℝ),0)) :
    ∃ g : HyperbolicMotion, g.1 ∈ U ∧
      ∀ i t, t ∈ Icc 0 1 → hyperbolicMotion g (c t) ≠ d i t := by
  let bad := ⋃ i, collisionTrace c (d i)
  have dim : dimH bad ≤ 1 := by
    rw [show bad = _ from rfl,dimH_iUnion]
    exact iSup_le fun i ↦ collisionTrace_dimH hc (hd i)
  have dense : Dense badᶜ := dense_compl_of_dimH_lt_finrank
    (dim.trans_lt (by rw [plane_dim]; norm_num))
  have hpos : {p : ℝ × ℝ | 0 < p.1} ∈ 𝓝 ((1:ℝ),0) := (isOpen_lt continuous_const continuous_fst).mem_nhds one_pos
  obtain ⟨p,hp,hgood⟩ := (mem_closure_iff_nhds.mp (dense ((1:ℝ),0))) _ (inter_mem hU hpos)
  refine ⟨⟨p,hp.2⟩,hp.1,?_⟩
  intro i t ht h
  apply hgood
  exact mem_iUnion.mpr ⟨i,t,ht,(parameter_of_collision h).symm⟩

end CurvatureSign.Transport

