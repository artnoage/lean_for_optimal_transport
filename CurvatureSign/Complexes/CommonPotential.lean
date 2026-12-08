module

public import CurvatureSign.Metric.GenerationConclusions
public import CurvatureSign.Metric.SchemeRate
public import EVIPaper.Sec5.Generation

/-!
# Generation from the common potential of a compact complex

Author: codex
-/

@[expose] public section

namespace CurvatureSign

open Set Real Filter Topology EVIPaper EVIPaper.Sec2 EVIPaper.Sec5 MetricFlows
open scoped BigOperators NNReal

variable {X : Type*} [MetricSpace X]

/-- Equation (e:compact-transfer) for every three prescribed geodesics with common origin. -/
def CommonPotentialBound (B : X → ℝ) (C : ℝ) : Prop :=
  ∀ {a x b w : X} {ξ ζ η : ℝ → X}, IsGeodesicBetween ξ x a → IsGeodesicBetween ζ x b →
    IsGeodesicBetween η x w →
    Fsq w b - Fsq w x - (B a + B b - 2*B x) ≤
      upProd ξ η + C*(sqrt (DeltaSq ξ ζ) + dist x a^2 + dist x b^2)

private theorem abs_fsq_sub_le {D : ℝ} (hd : ∀ x y : X, dist x y ≤ D) (w y x : X) :
    |Fsq w y - Fsq w x| ≤ D*dist y x := by
  have h := mul_le_mul (abs_dist_sub_le y x w)
    (show (dist y w+dist x w)/2 ≤ D by linarith only [hd y w,hd x w])
    (by positivity) dist_nonneg
  rw [show Fsq w y-Fsq w x = (dist y w-dist x w)*((dist y w+dist x w)/2) by unfold Fsq; ring,
    abs_mul,abs_of_nonneg (by positivity : 0 ≤ (dist y w+dist x w)/2),mul_comm D]
  exact h

/-- Summing the static increments leaves the two boundary edges. The constant
is the diameter bound plus the Lipschitz constant of the common potential. -/
theorem CommonPotentialBound.finiteChain {B : X → ℝ} {C D : ℝ} {L : ℝ≥0}
    (H : CommonPotentialBound B C) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hd : ∀ x y : X, dist x y ≤ D) (hB : LipschitzWith L B)
    {back : X → X → ℝ → X} (hback : ∀ x a, IsGeodesicBetween (back x a) x a)
    (s : Set X) (φ : X → EReal) (lam : ℝ) {r : ℝ} (hr : 0 < r) :
    FiniteChainComparison s φ lam back r (D+L) C (fun _ ↦ 0) := by
  refine ⟨hr,by positivity,hC,fun _ _ ↦ le_rfl,fun _ _ _ _ _ ↦ le_rfl,rfl,tendsto_const_nhds,
    fun x _ a _ _ ↦ hback x a,?_⟩
  intro N _ u w fwd obs A
  let G (j : ℕ) := Fsq w (u j)-B (u j)
  let P (j : ℕ) := upProd (back (u (j+1)) (u j)) (obs j)
  let E (j : ℕ) := C*(sqrt (DeltaSq (back (u (j+1)) (u j)) (fwd j)) +
    dseq u (j+1)^2 + dseq u (j+2)^2)
  have hn := sum_spatial_nodes (fun j ↦ B (u j)) G (fun j ↦ P j + E j) N (by
    intro i hi
    have Hn := H (hback (u (i+1)) (u i)) (A.forward i hi).1 (A.observed i hi).1
    dsimp [G,P,E]
    rw [dseq_succ,dseq_succ]
    rw [dist_comm (u (i+1)) (u i)] at Hn
    linarith only [Hn])
  have hedge (i : ℕ) : |G (i+1)-G i| ≤ (D+L)*dseq u (i+1) := by
    have h₁ := abs_fsq_sub_le hd w (u (i+1)) (u i)
    have h₂ := hB.dist_le_mul (u (i+1)) (u i)
    rw [Real.dist_eq] at h₂
    change |(Fsq w (u (i+1))-B (u (i+1)))-(Fsq w (u i)-B (u i))| ≤ _
    rw [sub_sub_sub_comm, dseq_succ, dist_comm (u i) (u (i+1))]
    exact (abs_sub _ _).trans ((add_le_add h₁ h₂).trans (by ring_nf; exact le_rfl))
  have hfirst := (le_abs_self _).trans (hedge 0)
  have hlast := (neg_abs_le _).trans' (neg_le_neg (hedge N))
  rw [Finset.sum_add_distrib] at hn
  change _ ≤ (∑ j ∈ Finset.range N, P j) + _ + _
  simp only [mul_zero,add_zero]
  change _ ≤ (∑ j ∈ Finset.range N, P j)+(D+L)*(dseq u 1+dseq u (N+1))+∑ j ∈ Finset.range N, E j
  dsimp only [G] at hn
  linarith only [hn,hfirst,hlast]

/-- Compactness gives a full exact scheme from every point of the effective domain
at every positive mesh, including points of infinite descending slope. -/
theorem compact_exact_scheme [CompactSpace X] {φ : X → EReal} (hlsc : LowerSemicontinuous φ)
    {h : ℝ} (hh : 0 < h) {x : X} (hx : x ∈ dom φ) :
    ∃ U : ℕ → X, U 0 = x ∧ IsMMScheme φ h U := by
  apply exists_scheme_of_invariant (K := dom φ) Subset.rfl (fun _ ha _ hs ↦ hs.mem_dom hh ha) _ hx
  intro a _
  obtain ⟨z,_,hz⟩ := ((lowerSemicontinuous_mmFunctional hlsc h a).lowerSemicontinuousOn univ).exists_isMinOn
    ⟨x,mem_univ x⟩ isCompact_univ
  exact ⟨z,fun y ↦ hz (mem_univ y)⟩

/-- Final implication of Theorem `t:compact-complex` on either compact space once its common
potential inequality is known. The finite-chain theorem gives uniqueness,
local uniform convergence from finite energy, and the finite-slope rate. -/
theorem CommonPotentialBound.compact_generation [CompactSpace X] (g : GeodesicSpace X)
    {B : X → ℝ} {C : ℝ} {L : ℝ≥0} (H : CommonPotentialBound B C) (hC : 0 ≤ C)
    (hB : LipschitzWith L B) {φ : X → EReal} {lam : ℝ} (hbot : NeverBot φ)
    (hdom : (dom φ).Nonempty) (hlsc : LowerSemicontinuous φ) (hφ : MSConvex φ lam) :
    (∃ S, MovementConclusions φ lam S) ∧
    ∀ x ∈ dom φ, ∀ h : ℝ, 0 < h → ∃ U : ℕ → X, U 0 = x ∧ IsMMScheme φ h U := by
  classical
  refine ⟨finiteChain_generation ⟨inferInstance,g,hbot,hdom,hlsc,hφ⟩ ?_,
    fun _ hx _ hh ↦ compact_exact_scheme hlsc hh hx⟩
  intro x _
  choose back hback using g.exists_geodesic
  let D := Metric.diam (univ : Set X)
  have hd (x y : X) : dist x y ≤ D := Metric.dist_le_diam_of_mem isCompact_univ.isBounded
    (mem_univ x) (mem_univ y)
  refine ⟨univ,isClosed_univ,isCompact_univ.isBounded,by simp,back,1,D+L,C,fun _ ↦ 0,?_⟩
  exact H.finiteChain hC Metric.diam_nonneg hd hB hback _ φ lam zero_lt_one

end CurvatureSign
