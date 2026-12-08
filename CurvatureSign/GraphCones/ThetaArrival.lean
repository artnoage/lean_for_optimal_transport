module

public import CurvatureSign.GraphCones.ThetaRoutes

/-!
# Positive excess for the pure arrival test on a theta cone

The observer stays on page 1 at a fixed positive multiple of εe₀+eβ.
The node on page 0 is an exact minimizer. At this node the shortest route
to the observer goes through the terminal ray.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.GraphCone.ThetaBook

open Set Real EVIPaper EVIPaper.Sec2 EVIPaper.Sec3 EVIPaper.Sec5 EVIPaper.PhysicalCone MetricFlows

variable (T : ThetaBook)

def firstPage : Fin T.m := ⟨0,by have := T.pages; omega⟩
def observerPage : Fin T.m := ⟨1,by have := T.pages; omega⟩
def thirdPage : Fin T.m := ⟨2,by have := T.pages; omega⟩

noncomputable def epsilon : ℝ := (1/2) / (T.C + cos T.β)

theorem epsilon_spec : 0 < T.epsilon ∧ T.epsilon ≤ 1/2 ∧ T.epsilon * (T.C + cos T.β) < 1 := by
  have hpos := T.boundary_gap
  refine ⟨div_pos (by norm_num) hpos,(div_le_iff₀ hpos).mpr ?_,?_⟩
  · linarith only [T.two_le_C,neg_one_le_cos T.β]
  · rw [epsilon,div_mul_cancel₀ _ hpos.ne']
    norm_num

noncomputable def arrivalVector (s : ℝ) : ℂ := T.vector (s*T.epsilon) s
noncomputable def arrivalPoint (i : Fin T.m) (s : ℝ) : T.Cone := (T.edge i).chart (T.arrivalVector s)
noncomputable def tangentFactor : ℝ := T.epsilon*cos T.β + 1
noncomputable def normalFactor : ℝ := T.epsilon*sin T.β

theorem factors_pos : 0 < T.tangentFactor ∧ 0 < T.normalFactor := by
  refine ⟨?_,mul_pos T.epsilon_spec.1 T.sin_pos⟩
  unfold tangentFactor
  linarith only [T.epsilon_spec.2.1,mul_le_mul_of_nonneg_left (neg_one_le_cos T.β) T.epsilon_spec.1.le]

theorem arrival_mem {s : ℝ} (hs : 0 ≤ s) : T.arrivalVector s ∈ closedSector T.β :=
  T.vector_mem (mul_nonneg hs T.epsilon_spec.1.le) hs

theorem arrival_components (s : ℝ) : component T.β (T.arrivalVector s) = s*T.tangentFactor ∧
    T.inward (T.arrivalVector s) = s*T.normalFactor := by
  simp only [arrivalVector,T.component_vector,T.inward_vector,tangentFactor,normalFactor]
  constructor <;> ring

/-- In the notation δ = β − arg(q) of the paper this gives 0 < δ < β/2,
with the same explicit ε that selects the terminal form at the exact step. -/
theorem arrival_angle {s : ℝ} (hs : 0 < s) : 0 < T.β - (T.arrivalVector s).arg ∧
    T.β - (T.arrivalVector s).arg < T.β/2 := by
  have hi := T.vector_arg_interior (mul_pos hs T.epsilon_spec.1) hs
  have hh : T.β/2 < (T.arrivalVector s).arg := by
    apply T.terminal_half_of_support (T.arrival_mem hs.le)
    rw [(T.arrival_components s).1]
    change s*T.epsilon+s*cos T.β < s*(T.epsilon*cos T.β+1)
    have hε : 0 < 1-T.epsilon := by linarith only [T.epsilon_spec.2.1]
    linarith only [mul_pos hs (mul_pos hε (show 0 < 1-cos T.β by linarith only [T.cos_neg]))]
  exact ⟨sub_pos.mpr hi.2,by linarith only [hh]⟩

theorem arrival_energy {i : Fin T.m} (hi : i.val < 2) {s : ℝ} (hs : 0 < s) :
    T.energy (T.arrivalPoint i s) = -(s*T.tangentFactor) := by
  exact (T.active_at_minimizer hi hs T.epsilon_spec.1.le T.epsilon_spec.2.2).trans
    (congrArg Neg.neg (T.arrival_components s).1)

theorem arrival_exact {i : Fin T.m} (hi : i.val < 2) {τ : ℝ} (hτ : 0 < τ) :
    IsMMStep (fun y ↦ (T.energy y : EReal)) τ (T.anchor (τ*T.epsilon)) (T.arrivalPoint i τ) :=
  T.exact_at_page hi hτ T.epsilon_spec.1.le T.epsilon_spec.2.2

theorem arrival_distance {i j : Fin T.m} (hij : i ≠ j) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    dist (T.arrivalPoint i s) (T.arrivalPoint j t)^2 =
      (s*T.tangentFactor - t*T.tangentFactor)^2 + (s*T.normalFactor + t*T.normalFactor)^2 := by
  have hs' := (T.arrival_angle hs).2
  have ht' := (T.arrival_angle ht).2
  rw [arrivalPoint,arrivalPoint,T.dist_sq_across_terminal hij (T.arrival_mem hs.le) (T.arrival_mem ht.le)
    (by linarith only [hs',ht']), (T.arrival_components s).1,(T.arrival_components t).1,
    (T.arrival_components s).2,(T.arrival_components t).2]

/-- The excess in the paper equals 2 τ σ (ε sin β)² when w = σq.
The physical observer radius is σ‖q‖. -/
theorem arrival_excess {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) :
    let a := T.anchor (τ*T.epsilon)
    let x := T.arrivalPoint T.firstPage τ
    let w := T.arrivalPoint T.observerPage σ
    observedIncrement a x w + τ^2/2 - τ*(T.energy w - T.energy x) = 2*τ*σ*T.normalFactor^2 := by
  dsimp only
  have hij : T.firstPage ≠ T.observerPage := fun he ↦ Nat.zero_ne_one (congrArg Fin.val he)
  have ha := mul_nonneg hτ.le T.epsilon_spec.1.le
  have hd : dist (T.anchor (τ*T.epsilon)) (T.arrivalPoint T.observerPage σ)^2 =
      (τ*T.epsilon*cos T.β - σ*T.tangentFactor)^2 + (τ*T.epsilon*sin T.β - σ*T.normalFactor)^2 := by
    rw [← T.chartPoint_anchor T.observerPage ha, chartPoint,arrivalPoint,
      T.dist_sq_same _ (T.vector_mem ha (le_refl 0)) (T.arrival_mem hσ.le),
      (T.arrival_components σ).1,(T.arrival_components σ).2,T.component_vector,T.inward_vector,add_zero]
  rw [observedIncrement,Fsq,Fsq,T.arrival_distance hij hτ hσ,hd,
    T.arrival_energy (i := T.observerPage) (by change 1 < 2; decide) hσ,
    T.arrival_energy (i := T.firstPage) (by change 0 < 2; decide) hτ]
  unfold tangentFactor normalFactor
  ring

end CurvatureSign.GraphCone.ThetaBook
