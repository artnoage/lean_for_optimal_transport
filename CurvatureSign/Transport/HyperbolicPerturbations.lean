module

public import CurvatureSign.Transport.CollisionParameters
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Simultaneous collision removal by small hyperbolic isometries

Choose one affine motion per particle. At each finite induction step the
new path avoids all previously perturbed paths over the full unit interval.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.Transport

open Set Metric Filter EVIPaper.Sec2
open scoped UpperHalfPlane Topology

variable {ι : Type*} [Finite ι] {c : ι → ℝ → ℍ}

/-- Given a finite family of hyperbolic geodesics, even with repeated or
stationary paths, one motion per label can simultaneously avoid all
collisions while keeping every motion in the prescribed neighbourhood. -/
theorem exists_collision_free_motions (hc : ∀ i, IsGeodesic (c i))
    {U : Set (ℝ × ℝ)} (hU : U ∈ 𝓝 ((1:ℝ),0)) :
    ∃ g : ι → HyperbolicMotion, (∀ i, (g i).1 ∈ U) ∧
      ∀ t ∈ Icc 0 1, Function.Injective (fun i ↦ hyperbolicMotion (g i) (c i t)) := by
  classical
  have on_set (S : Finset ι) : ∃ g : ι → HyperbolicMotion, (∀ i, (g i).1 ∈ U) ∧
      ∀ t ∈ Icc 0 1, InjOn (fun i ↦ hyperbolicMotion (g i) (c i t)) (S : Set ι) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ ↦ identityMotion,fun _ ↦ mem_of_mem_nhds hU,fun _ _ ↦ by simp only [Finset.coe_empty,injOn_empty]⟩
    | insert i S hi ih =>
      obtain ⟨g,hg,hfree⟩ := ih
      let targets := fun j : {j // j ∈ S} ↦ fun t : ℝ ↦ hyperbolicMotion (g j.1) (c j.1 t)
      obtain ⟨p,hp,ha⟩ := exists_motion_avoiding (hc i) (d := targets)
        (fun j ↦ hyperbolicMotion_geodesic (g j.1) (hc j.1)) hU
      refine ⟨Function.update g i p,?_,?_⟩
      · intro j
        by_cases e : j = i
        · simpa only [e,Function.update_self] using hp
        · simpa only [Function.update_of_ne e] using hg j
      · intro t ht
        rw [Finset.coe_insert,injOn_insert hi]
        constructor
        · intro j hj k hk eq
          have ej : j ≠ i := fun e ↦ hi (e ▸ hj)
          have ek : k ≠ i := fun e ↦ hi (e ▸ hk)
          apply hfree t ht hj hk
          simpa only [Function.update_of_ne ej,Function.update_of_ne ek] using eq
        · rintro ⟨j,hj,eq⟩
          have ej : j ≠ i := fun e ↦ hi (e ▸ hj)
          apply ha ⟨j,hj⟩ t ht
          simpa only [Function.update_self,Function.update_of_ne ej,targets] using eq.symm
  let _ := Fintype.ofFinite ι
  obtain ⟨g,hg,hfree⟩ := on_set Finset.univ
  exact ⟨g,hg,fun t ht ↦ by simpa only [Finset.coe_univ,injOn_univ] using hfree t ht⟩

/-- Collision-free perturbations can be made in a sequence converging to
the identity for every label, with the same motions for all times. -/
theorem collision_free_motion_sequence (hc : ∀ i, IsGeodesic (c i)) :
    ∃ g : ℕ → ι → HyperbolicMotion, (∀ i, Tendsto (fun n ↦ g n i) atTop (𝓝 identityMotion)) ∧
      ∀ n t, t ∈ Icc 0 1 → Function.Injective (fun i ↦ hyperbolicMotion (g n i) (c i t)) := by
  have near (n : ℕ) := exists_collision_free_motions hc
    (Metric.ball_mem_nhds ((1:ℝ),0) (by positivity : 0 < 1 / ((n:ℝ)+1)))
  choose g hball hfree using near
  refine ⟨g,fun i ↦ ?_,hfree⟩
  apply tendsto_subtype_rng.mpr
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hball n i).le) tendsto_one_div_add_atTop_nhds_zero_nat

end CurvatureSign.Transport

